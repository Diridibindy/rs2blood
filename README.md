# rs2blood

> [!IMPORTANT]
> **This project is no longer maintained.** For translating Rust to Blood, see
> [blood-anything](https://github.com/cmdr-chara/blood-anything) instead, which looks more promising. Its typed Rust
> translator is being developed in [pull request #1](https://github.com/cmdr-chara/blood-anything/pull/1).

An experimental **Rust → [Blood](https://blood-lang.org/)** transpiler built directly on `rustc`'s compiler internals (`rustc_driver`, `TyCtxt`, and typed, macro-expanded HIR), paired with a self-contained pure Blood runtime (`runtime/rt` and `runtime/rs`).

Instead of parsing syntax with regexes or Tree-sitter, `rs2blood` runs as a `rustc` driver (or `RUSTC_WORKSPACE_WRAPPER` under Cargo) after Rust type checking and macro expansion. It emits complete Blood packages per crate, replacing only unsupported sub-expressions with loud, typed `rt.todo("reason")` stubs and recording every gap in `gaps.tsv`.

> **Status when development stopped (December 2026):** `rs2blood` translates real upstream Rust crates (generics, sorting/graph/string/DP algorithms, bit-level IEEE-754 math, binary parsers, iterator pipelines, `Result`/`?`, `Cell`/`RefCell`/`Rc`, `dyn Trait`, and multi-crate Cargo workspaces up to 500k+ LOC) into Blood with **zero `[load]` errors** across all 10 standard benchmark crates (`TheAlgorithms/Rust`, `libm`, `serde_json`, `regex`, `image`, `imageproc`, `itertools`, `log`, `ryu`, `itoa`) and produces natively runnable Blood binaries verified with `blood test --engine native`. Complex external crates still hit `[check]`/`[access]` errors or `rt.todo` gaps — see [Current limits](#current-limits) below.

## What it translates

- **Types & items:** structs, tagged enums (with `discr`/`from_discr` helpers), tuples, arrays, slices, generics, inherent impls, traits, constants, and module hierarchies mapped to dotted Blood namespaces.
- **Targeted monomorphization:** concrete call-site instantiation via `rustc`'s `EarlyBinder`/`Instance::try_resolve` for local generic functions and traits with associated types or generic type parameters (e.g., `libm`'s IEEE-754 `Float`/`Int`/`CastInto` traits), emitting clean monomorphic Blood functions (`floor__f64`, `sqrt_round__f32`, etc.).
- **Borrowing & mutation:** `&T` / `&mut T` / owned parameters (`view` / `mut` / `move`), `&mut T` place lending/checkout (`src/lend.rs`), custom `Deref` call-graph propagation, and whole-call-graph interior-mutability propagation (`Cell`, `RefCell`, `Mutex`, `RwLock`, `OnceLock`, `Atomic*` → `mut` parameters in `src/shared.rs`).
- **Shared state & globals:** `Rc<RefCell<T>>` / `Arc` lowered to generational `rt.Arena<T>` + `rt.Handle<T>` inside a passed `mut cx: rs.Cx`; mutable `static` and `thread_local!` items collected into per-module `Globals` structs in `Cx`.
- **Trait objects (`dyn Trait`):** workspace-wide closed enum generation (`gen/_dyn/`) with `match` dispatch and downcasting (`src/dyns.rs`), plus generic lowering for non-escaping `&dyn Trait` parameters.
- **Iterators & patterns:** iterator chains (`map`, `filter`, `filter_map`, `flat_map`, `enumerate`, `skip`, `step_by`, `zip`, `rev`, `fold`, `sum`, `collect`, etc.) fused into imperative loops (`src/iter.rs`); destructuring patterns, non-literal `const` pattern guards, slice patterns, irrefutable single-variant enum `let`s, and mutating enum-payload matches (`src/pat.rs`).
- **Effects & errors:** call-graph I/O effect inference (`needs { std.sys.Host }`), `Result`/`?`, and Blood `fails { E }` support.
- **Stdlib & expanded macros:** stdlib method mapping (`src/stdmap.rs`, `runtime/rs/`) and lowered macro decoding (`format_args!`, assertions, panics, `vec!`, logging in `src/macros.rs`).
- **Multi-crate Cargo workspaces:** cross-crate metadata (`facts.tsv`, `needs.tsv`, `dyn.tsv`, `arenas.tsv`, `holes.tsv`), per-crate `gaps.tsv` accounting, and optional per-item hand overrides.

## Prerequisites

- **Rust nightly** with the `rustc-dev` component (tested on `rustc 1.103.0-nightly`, 2026-12-22):
  ```sh
  rustup toolchain install nightly --component rustc-dev,llvm-tools-preview
  ```
- **Blood compiler** (`blood` 0.0.19 / 0.0.20) on `PATH` or at `~/.blood/bin/blood`.
- Python 3.11+ (used by the CLI wrapper for `Cargo.toml` parsing and optional `stub_load.py`).

## Quick start

### 1. Run the bundled runtime tests

```sh
./rs2blood test-rt
```

### 2. Translate and run a standalone Rust file

```sh
./rs2blood file examples/algorithms.rs /tmp/algo-port
cp examples/algorithms_test.blood /tmp/algo-port/gen/
./rs2blood check /tmp/algo-port -- test
```

### 3. Translate a Cargo crate or multi-crate workspace

```sh
# Single library crate (reads crate name from Cargo.toml):
./rs2blood cargo /path/to/crate/Cargo.toml /tmp/crate-port
./rs2blood check /tmp/crate-port

# Multi-crate workspace (translate selected crates and treat peers as workspace crates):
./rs2blood cargo /path/to/workspace/Cargo.toml /tmp/ws-port \
  --crates my_core,my_engine \
  --ours "my_*"
```

Pass `STUB=1` to `./rs2blood check` to automatically replace load-stage failing function bodies with `rt.todo(...)` via `stub_load.py` so you can inspect downstream type/borrow errors across the rest of the crate. `STUB=2` goes on with every definition a later stage refuses, so the remainder checks and runs; `stubbed.tsv` lists what was replaced and `first.out` holds the first full list of refusals.

### Environment variables

| Variable | Purpose |
| --- | --- |
| `RS2BLOOD_TOOLCHAIN` | `rustup` nightly channel name (default: `nightly`) |
| `RS2BLOOD_TOOLCHAIN_DIR` | Explicit path to a nightly `rustc` sysroot (overrides `rustup`) |
| `RS2BLOOD_CRATES` | Comma-separated crate names or `prefix*` patterns to translate |
| `RS2BLOOD_OURS` | Comma-separated workspace peer crate patterns treated as translated crates |
| `RS2BLOOD_OUT` | Output `gen/` directory (when invoking `target/rs2blood` directly) |
| `RS2BLOOD_TRACE=1` | Print internal translator panic traces |

## Repository layout

- `src/` — `rustc_driver` translator (~7,100 LOC across 18 modules).
- `runtime/rt/` — self-contained pure Blood runtime (`Arena`/`Handle`, math, formatting, text, `glam`, `rt.todo`/`rt.panic`) + unit tests.
- `runtime/rs/` — `rs` namespace glue (`rs.blood`, `io.blood`) backing translated stdlib/I/O calls.
- `rs2blood` — CLI wrapper for `build`, `file`, `cargo`, `check`, and `test-rt`.
- `stub_load.py` — helper for isolating load-stage errors during large migrations.
- `examples/` — self-contained Rust showcase (`algorithms.rs`) and Blood test suite (`algorithms_test.blood`).

## Current limits

Development has stopped, so these limits will stay:

- **Not drop-in 100% automatic on arbitrary crates:** Because `rs2blood` emits 100% of a crate (rather than skipping unsupported functions), large external crates typically clear `[load]` cleanly but still have `[check]` / `[access]` errors or `rt.todo` gaps that require iterative translator fixes or hand overrides.
- **Polymorphic associated types & generic traits:** Concrete call sites on local traits with associated types or generic parameters are monomorphized automatically, while uninstantiated polymorphic definitions (and cross-crate generic traits) still fall back to `rt.Opaque` or `[check]` errors.
- **`unsafe`, raw pointers, `MaybeUninit`, `u128`/`i128`:** Raw pointer arithmetic, `MaybeUninit`, inline assembly, and true 128-bit arithmetic emit `rt.todo` stubs (`u128`/`i128` values are kept in 64 bits: arithmetic and conversions that do not fit trap, shifts and wrapping operations are gaps).
- **Complex borrows & trait features:** Returning references to struct fields, `Rc<T>` → `Rc<dyn Trait>` coercion, `dyn Any` downcasting, trait methods with their own type parameters called through a trait, blanket impls, and `serde` derives remain incomplete and emit `rt.todo` gaps.
- **External crate APIs:** Calls into third-party Rust crates without a Blood runtime shim emit `rt.todo("std: ...")` and are tallied in `wants.tsv`.
- **No automatic equivalence proof:** Passing `blood check` verifies type/borrow safety, not behavioral equivalence. Always run differential tests against the original Rust implementation (especially around integer overflow, floating-point edge cases, and drop/cleanup semantics).
- **Pinned to `rustc_private`:** Because `rs2blood` links against `rustc` internals, newer Rust nightlies may occasionally require small API adjustments in `src/`.

## License

[MIT](LICENSE): do what you like with it, as long as you keep the copyright notice.

Two runtime files are not covered by it, because they are based on glibc:
`runtime/rt/src/math.blood` and `runtime/rt/src/libm_tables.blood` are LGPL-2.1-or-later
([text](LICENSES/LGPL-2.1.txt)). `runtime/rt/src/glam.blood` follows the [glam](https://github.com/bitshifter/glam-rs)
library, whose MIT notice is in [LICENSES/MIT-glam.txt](LICENSES/MIT-glam.txt).
