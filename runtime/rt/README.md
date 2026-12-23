# `rt`: pure Blood runtime for `rs2blood`

Self-contained Blood runtime (`rt.*`) used by Rust code translated with `rs2blood`. Zero external
package dependencies.

## Modules

- `arena.blood` — generational `Arena<T>` + 8-byte `Copy` `Handle<T>` for `Rc<RefCell<T>>` / `Arc`
  checkout (`take` / `put` / `at` / `retain` / `release`).
- `fmt.blood`, `text.blood`, `num.blood` — Rust-compatible formatting, UTF-8/ASCII helpers, and
  numeric conversions.
- `math.blood`, `libm_tables.blood` — pure Blood math functions matching Rust `f32`/`f64` behavior.
- `glam.blood` — pure Blood implementation of `glam` vector/matrix/quaternion types.
- `vec.blood` — vector/slice helpers.
- `todo.blood` — `rt.todo<T>(reason)` and `rt.panic<T>(msg)` trapping stubs that keep partially
  translated functions type-correct.

## Testing

```sh
blood test runtime/rt
```
