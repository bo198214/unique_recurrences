# unique_recurrences

When does a recurrence that determines a sequence on the integers have a *unique* holomorphic
extension? This repository treats several recurrences, each with formal proofs in Lean 4 (Mathlib) and
a text for human readers. In the texts every result is marked as proved in Lean or on paper only.

| Recurrence | Text | Lean |
|---|---|---|
| `F(z+2) = F(z+1) + F(z)` (Fibonacci) | [`tex/fibonacci.tex`](tex/fibonacci.tex) ([PDF](tex/fibonacci.pdf)) | `Fibonacci.lean`, `Selection.lean` |
| `F(z+1) = a F(z)` (exponential) | [`tex/exponential.tex`](tex/exponential.tex) ([PDF](tex/exponential.pdf)) | `Exponential.lean`, `ExponentialNegative.lean`, `ExponentialReal.lean` |

The Lean files are in `UniqueRecurrences/`. Shared by all recurrences: `Periodic.lean` and
`PeriodicStrip.lean` (1-periodic entire functions of restricted growth are trigonometric polynomials or
constant).

## Main results

**Fibonacci.** Let `F` be an entire solution with `F(0) = 0`, `F(1) = 1` and `F(z) = o(exp(2π|Im z|))` on the
strip `0 ≤ Re z ≤ 2`. If `F` is real on the real axis and `|F(x+1) F(x-1) - F(x)²| ≤ 1` for all real `x`, then
`F(z) = (φ^z - cos(πz) φ^(-z)) / √5`. In Lean: `FibEntire.eq_fibSol_zero_of_cassini`.

**Exponential.** Let `F` be an entire solution with `F(0) = 1`, and consider one strip `l ≤ Re z < l + 1`.

- If `F` is bounded there, then `a > 0` and `F(z) = a^z` (`ExpEntire.eq_cpow_of_bounded`).
- If `F(z) = o(exp(π|Im z|))` there, then `a` is not a negative real number and `F(z) = a^z`, the principal
  power (`ExpEntire.eq_cpow_of_pi`).
- For `a = -r < 0`, growth `o(exp(3π|Im z|))` leaves `r^z (cos πz + τ sin πz)`; if `F` is real on the real axis and
  `|F(x)| ≤ r^x`, then `τ = 0` (`ExpEntire.eq_negSol_zero`).
- On the real line, without holomorphy: positive and log-convex forces `F(x) = a^x`
  (`real_eq_rpow_of_logConvex`).

## Building

```
lake exe cache get   # download the prebuilt Mathlib
lake build
cd tex && latexmk -pdf fibonacci.tex exponential.tex
```
