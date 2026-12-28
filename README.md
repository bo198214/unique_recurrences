# unique_recurrences

When does a recurrence that determines a function on the integers have a *unique* holomorphic extension?
This repository develops one answer, modelled on Wielandt's theorem for the Gamma function: a holomorphic solution is
unique once it is **bounded, or of limited growth, on a fundamental region** of the recurrence. The proofs are
formalised in Lean 4 (Mathlib) and explained in a paper for human readers.

- **Paper:** [`tex/boundedness.tex`](tex/boundedness.tex) ([PDF](tex/boundedness.pdf)). Every result is marked as
  proved in Lean or on paper only.
- **Supplements** with more detail on single recurrences: [`fibonacci`](tex/fibonacci.pdf),
  [`exponential`](tex/exponential.pdf), [`gamma`](tex/gamma.pdf), and the section [`abel`](tex/sections/abel.tex).

## Lean files (`UniqueRecurrences/`)

| file | content |
|---|---|
| `Periodic`, `PeriodicStrip`, `PeriodicLine` | 1-periodic entire functions of restricted growth |
| `Principle` | the principle for first-order recurrences and its limit; power sums, even-indexed Fibonacci numbers, powers of the factorial |
| `Exponential`, `ExponentialNegative`, `ExponentialReal` | `F(z+1) = a F(z)` |
| `GammaBounds`, `Gamma` | `F(z+1) = z F(z)`: Wielandt's theorem and weaker growth conditions |
| `Fibonacci`, `Selection` | `F(z+2) = F(z+1) + F(z)`: the one-parameter family and conditions that select one member |
| `Abel`, `AbelExample` | Abel functions on a sickle between two fixed points (after arXiv:1006.3981) |

## Building

```
lake exe cache get   # download the prebuilt Mathlib
lake build
cd tex && latexmk -pdf boundedness.tex
```
