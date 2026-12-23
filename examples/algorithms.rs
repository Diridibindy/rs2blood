//! Self-contained Rust example showcasing features `rs2blood` translates cleanly:
//! generics, slice mutation, closures, pattern matching, iterator fusion, `Result`/`?`,
//! `Cell` interior mutability, and `dyn Trait` dispatch.

use std::cell::Cell;

pub fn binary_search<T: Ord>(item: &T, arr: &[T]) -> Option<usize> {
    let mut left = 0;
    let mut right = arr.len();
    while left < right {
        let mid = left + (right - left) / 2;
        match item.cmp(&arr[mid]) {
            std::cmp::Ordering::Less => right = mid,
            std::cmp::Ordering::Greater => left = mid + 1,
            std::cmp::Ordering::Equal => return Some(mid),
        }
    }
    None
}

pub fn insertion_sort<T: Ord>(arr: &mut [T]) {
    for i in 1..arr.len() {
        let mut j = i;
        while j > 0 && arr[j] < arr[j - 1] {
            arr.swap(j, j - 1);
            j -= 1;
        }
    }
}

pub fn sieve_primes(limit: usize) -> Vec<usize> {
    if limit < 2 {
        return Vec::new();
    }
    let mut is_prime = vec![true; limit + 1];
    is_prime[0] = false;
    is_prime[1] = false;
    let mut p = 2;
    while p * p <= limit {
        if is_prime[p] {
            let mut m = p * p;
            while m <= limit {
                is_prime[m] = false;
                m += p;
            }
        }
        p += 1;
    }
    is_prime
        .iter()
        .enumerate()
        .filter_map(|(i, &ok)| if ok { Some(i) } else { None })
        .collect()
}

pub fn sum_even_squares(nums: &[i32]) -> i32 {
    nums.iter()
        .copied()
        .filter(|x| x % 2 == 0)
        .map(|x| x * x)
        .sum()
}

pub fn parse_positive(text: &str) -> Result<i32, String> {
    let n: i32 = text.trim().parse().map_err(|_| "not an integer".to_string())?;
    if n <= 0 {
        return Err("must be positive".to_string());
    }
    Ok(n)
}

pub fn add_parsed(a: &str, b: &str) -> Result<i32, String> {
    Ok(parse_positive(a)? + parse_positive(b)?)
}

pub struct Counter {
    pub value: Cell<i32>,
}

impl Counter {
    pub fn bump(&self, delta: i32) {
        self.value.set(self.value.get() + delta);
    }
}

pub fn bump_twice(c: &Counter, delta: i32) {
    c.bump(delta);
    c.bump(delta);
}

pub trait Scorer {
    fn score(&self, x: i32) -> i32;
}

pub struct Linear {
    pub slope: i32,
    pub bias: i32,
}

pub struct Square;

impl Scorer for Linear {
    fn score(&self, x: i32) -> i32 {
        self.slope * x + self.bias
    }
}

impl Scorer for Square {
    fn score(&self, x: i32) -> i32 {
        x * x
    }
}

pub fn apply_scorer(s: &dyn Scorer, x: i32) -> i32 {
    s.score(x)
}
