# unique_recurrences

When does a recurrence that determines a sequence on the integers have a *unique* holomorphic
extension? This repository treats the Fibonacci recurrence `F(z+2) = F(z+1) + F(z)` and the Abel
equation `α(F(z)) = α(z) + 1` on a sickle between two fixed points, with formal proofs in Lean 4
(Mathlib) and text for human readers.

- **Text:** [`tex/fibonacci.tex`](tex/fibonacci.tex) ([PDF](tex/fibonacci.pdf)). Every result is marked
  as proved in Lean or on paper only.
- **Section on Abel functions:** [`tex/sections/abel.tex`](tex/sections/abel.tex), to be included in a larger text.
- **Lean:**
  - `UniqueRecurrences/Periodic.lean`: periodic entire functions of restricted growth (independent of Fibonacci)
  - `UniqueRecurrences/Fibonacci.lean`: structure of all solutions, the one-parameter family
  - `UniqueRecurrences/Selection.lean`: conditions that single out one solution
  - `UniqueRecurrences/Abel.lean`: uniqueness of Abel functions on a sickle (arXiv:1006.3981, Theorems 1 and 2,
    and a version with a boundedness condition)
  - `UniqueRecurrences/AbelExample.lean`: a sickle that fulfils all hypotheses, and an example showing that
    monotone imaginary part on the boundary arc is not enough

## Main result

Let `F` be an entire solution with `F(0) = 0`, `F(1) = 1` and `F(z) = o(exp(2π|Im z|))` on the strip
`0 ≤ Re z ≤ 2`. If `F` is real on the real axis and `|F(x+1) F(x-1) - F(x)²| ≤ 1` for all real `x`, then
`F(z) = (φ^z - cos(πz) φ^(-z)) / √5`.

In Lean: `FibEntire.eq_fibSol_zero_of_cassini`.

## Building

```
lake exe cache get   # download the prebuilt Mathlib
lake build
cd tex && latexmk -pdf fibonacci.tex
```
