# unique_recurrences

When does a recurrence that determines a sequence on the integers have a *unique* holomorphic
extension? This repository contains formal proofs in Lean 4 (Mathlib) and texts for human readers. In the
texts, every result is marked as proved in Lean or on paper only.

- **Fibonacci**, `F(z+2) = F(z+1) + F(z)`: [`tex/fibonacci.tex`](tex/fibonacci.tex) ([PDF](tex/fibonacci.pdf))
  - `UniqueRecurrences/Fibonacci.lean`: structure of all solutions, the one-parameter family
  - `UniqueRecurrences/Selection.lean`: conditions that single out one solution
- **Gamma function**, `F(z+1) = z F(z)`: [`tex/gamma.tex`](tex/gamma.tex) ([PDF](tex/gamma.pdf))
  - `UniqueRecurrences/GammaBounds.lean`: bounds for `Γ` and `1/Γ` on vertical lines and strips
  - `UniqueRecurrences/Gamma.lean`: Wielandt's theorem, sharper versions, and their optimality
- **Shared lemmas** on periodic entire functions, independent of the recurrence:
  - `UniqueRecurrences/Periodic.lean`: restricted growth on the whole plane
  - `UniqueRecurrences/PeriodicStrip.lean`: the same, from growth on one strip of width one
  - `UniqueRecurrences/PeriodicLine.lean`: a crude bound on a strip and a sharp bound on one line

## Main results

**Fibonacci.** Let `F` be an entire solution with `F(0) = 0`, `F(1) = 1` and `F(z) = o(exp(2π|Im z|))` on the strip
`0 ≤ Re z ≤ 2`. If `F` is real on the real axis and `|F(x+1) F(x-1) - F(x)²| ≤ 1` for all real `x`, then
`F(z) = (φ^z - cos(πz) φ^(-z)) / √5`.

In Lean: `FibEntire.eq_fibSol_zero_of_cassini`.

**Gamma function.** Let `F` be holomorphic on `Re z > 0` with `F(z+1) = z F(z)` and `F(1) = 1`. If
`|F(z)| ≤ C exp(c|Im z|)` on `1 ≤ Re z < 2` for some `c` and `C`, and
`F(1+iy) = o(√|y| exp(3π/2 |y|))`, then `F = Γ`. Wielandt's theorem (`F` bounded on the strip) is a
special case, and `o` cannot be replaced by `O`.

In Lean: `GammaSol.eq_Gamma_of_line`, `GammaSol.eq_Gamma_of_bounded`, `gammaWitness_line`.

## Building

```
lake exe cache get   # download the prebuilt Mathlib
lake build
cd tex && latexmk -pdf fibonacci.tex gamma.tex
```
