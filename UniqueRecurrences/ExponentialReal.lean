/-
# `F(x+1) = a F(x)` on the real line, without holomorphy

* `real_eq_rpow_of_logConvex`: positive and log-convex forces `F x = a^x` (the analogue of the
  Bohr-Mollerup theorem);
* `real_eq_rpow_of_cassini_nonneg`: continuous and `F(x+s) F(x-s) - F(x)^2 ≥ 0` for all real `x, s`
  forces `F x = a^x`;
* `real_eq_rpow_of_cassini_nonpos`: the same with `≤ 0` for positive `F`.
-/
import Mathlib

namespace UniqueRecurrences

/-- A convex 1-periodic function on `ℝ` is constant. -/
theorem convex_periodic_const {g : ℝ → ℝ} (hg : ConvexOn ℝ Set.univ g)
    (hper : ∀ x, g (x + 1) = g x) (x y : ℝ) : g x = g y := by
  have hp : Function.Periodic g 1 := hper
  have key : ∀ x y, g y ≤ g x := by
    intro x y
    obtain ⟨n, hn⟩ := exists_nat_ge |y - x|
    obtain ⟨h1, h2⟩ := abs_le.1 hn
    have h := hg.le_max_of_mem_Icc (Set.mem_univ (x - n)) (Set.mem_univ (x + n))
      (z := y) ⟨by linarith, by linarith⟩
    have e1 : g (x - n) = g x := by simpa using hp.sub_nat_mul_eq (x := x) n
    have e2 : g (x + n) = g x := by simpa using hp.nat_mul n x
    rwa [e1, e2, max_self] at h
  exact le_antisymm (key y x) (key x y)

/-- **Bohr-Mollerup for the exponential function.** -/
theorem real_eq_rpow_of_logConvex {a : ℝ} {F : ℝ → ℝ} (hrec : ∀ x, F (x + 1) = a * F x)
    (h0 : F 0 = 1) (hpos : ∀ x, 0 < F x) (hconv : ConvexOn ℝ Set.univ fun x => Real.log (F x))
    (x : ℝ) : F x = a ^ x := by
  have ha : 0 < a := by
    have := hrec 0
    rw [h0, mul_one] at this
    exact this ▸ hpos _
  have hlin : ConvexOn ℝ Set.univ fun x : ℝ => -Real.log a * x :=
    ((LinearMap.mul ℝ ℝ (-Real.log a)).convexOn convex_univ)
  have h := convex_periodic_const (hconv.add hlin) (fun x => by
    change Real.log (F (x + 1)) + -Real.log a * (x + 1) = Real.log (F x) + -Real.log a * x
    rw [hrec, Real.log_mul ha.ne' (hpos x).ne']; ring) x 0
  change Real.log (F x) + -Real.log a * x = Real.log (F 0) + -Real.log a * 0 at h
  rw [h0, Real.log_one, mul_zero, add_zero] at h
  rw [Real.rpow_def_of_pos ha, ← Real.exp_log (hpos x)]
  congr 1
  linarith

/-- A continuous 1-periodic `P` with `P(x+s) P(x-s) ≥ P(x)^2` has constant absolute value. -/
private lemma abs_const_of_cassini {P : ℝ → ℝ} (hc : Continuous P) (hper : ∀ x, P (x + 1) = P x)
    (h : ∀ x s, P x ^ 2 ≤ P (x + s) * P (x - s)) (x y : ℝ) : |P x| = |P y| := by
  have hp : Function.Periodic P 1 := hper
  obtain ⟨m, -, hm⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.2 zero_le_one)
    (hc.abs.continuousOn (s := Set.Icc (0 : ℝ) 1))
  have hmax : ∀ x, |P x| ≤ |P m| := by
    intro x
    have e : P (Int.fract x) = P x := by
      have := hp.sub_int_mul_eq (x := x) ⌊x⌋
      rw [mul_one] at this
      exact this
    rw [← e]
    exact hm ⟨Int.fract_nonneg x, (Int.fract_lt_one x).le⟩
  have key : ∀ x, |P x| = |P m| := by
    intro x
    refine le_antisymm (hmax x) ?_
    have h1 := h m (x - m)
    rw [show m + (x - m) = x by ring] at h1
    have h2 := (le_abs_self _).trans' h1
    rw [abs_mul, ← sq_abs] at h2
    have h3 := hmax (m - (x - m))
    rcases (abs_nonneg (P m)).eq_or_lt with h4 | h4
    · rw [← h4]; exact abs_nonneg _
    · nlinarith [abs_nonneg (P x)]
  rw [key x, key y]

/-- **Cassini expression with variable step, `≥ 0`.** Positivity of `F` and of `a` is a
consequence. -/
theorem real_eq_rpow_of_cassini_nonneg {a : ℝ} {F : ℝ → ℝ} (hc : Continuous F)
    (hrec : ∀ x, F (x + 1) = a * F x) (h0 : F 0 = 1)
    (h : ∀ x s, 0 ≤ F (x + s) * F (x - s) - F x ^ 2) : 0 < a ∧ ∀ x, F x = a ^ x := by
  have ha : 0 < a := by
    have h1 := h 0 (1 / 2)
    have h2 := hrec (-(1 / 2))
    rw [show -(1 / 2 : ℝ) + 1 = 0 + 1 / 2 by norm_num] at h2
    rw [h2, h0, zero_sub] at h1
    by_contra hn
    nlinarith [mul_nonneg (neg_nonneg.2 (not_lt.1 hn)) (sq_nonneg (F (-(1 / 2))))]
  refine ⟨ha, ?_⟩
  set P : ℝ → ℝ := fun x => F x * a ^ (-x) with hP
  have hq : ∀ x : ℝ, 0 < a ^ x := fun x => Real.rpow_pos_of_pos ha x
  have hPc : Continuous P := hc.mul (Real.continuous_const_rpow ha.ne' |>.comp continuous_neg)
  have hPper : ∀ x, P (x + 1) = P x := by
    intro x
    have e : a * a ^ (-(x + 1)) = a ^ (-x) := by
      conv_lhs => rw [← Real.rpow_one a, ← Real.rpow_mul ha.le, ← Real.rpow_add ha]
      ring_nf
    simp only [hP, hrec]
    linear_combination F x * e
  have hPh : ∀ x s, P x ^ 2 ≤ P (x + s) * P (x - s) := by
    intro x s
    have e : a ^ (-(x + s)) * a ^ (-(x - s)) = (a ^ (-x)) ^ 2 := by
      rw [← Real.rpow_add ha, sq, ← Real.rpow_add ha]; ring_nf
    have : P (x + s) * P (x - s) - P x ^ 2
        = (F (x + s) * F (x - s) - F x ^ 2) * (a ^ (-x)) ^ 2 := by
      simp only [hP]; linear_combination F (x + s) * F (x - s) * e
    nlinarith [mul_nonneg (h x s) (sq_nonneg (a ^ (-x)))]
  have hP0 : P 0 = 1 := by simp [hP, h0]
  have habs : ∀ x, |P x| = 1 := fun x => by
    rw [abs_const_of_cassini hPc hPper hPh x 0, hP0, abs_one]
  intro x
  -- `P x = P (x/2 + x/2) * P 0 ≥ P (x/2)^2 = 1`
  have h1 := hPh (x / 2) (x / 2)
  rw [add_halves, sub_self, hP0, mul_one, ← sq_abs, habs, one_pow] at h1
  have h2 : P x = 1 := le_antisymm ((le_abs_self _).trans (habs x).le) h1
  have e : a ^ (-x) * a ^ x = 1 := by rw [← Real.rpow_add ha]; simp
  simp only [hP] at h2
  linear_combination a ^ x * h2 - F x * e

/-- **Cassini expression with variable step, `≤ 0`,** for positive `F`. -/
theorem real_eq_rpow_of_cassini_nonpos {a : ℝ} {F : ℝ → ℝ} (hc : Continuous F)
    (hrec : ∀ x, F (x + 1) = a * F x) (h0 : F 0 = 1) (hpos : ∀ x, 0 < F x)
    (h : ∀ x s, F (x + s) * F (x - s) - F x ^ 2 ≤ 0) (x : ℝ) : F x = a ^ x := by
  obtain ⟨ha, hF⟩ := real_eq_rpow_of_cassini_nonneg (a := a⁻¹) (F := fun x => (F x)⁻¹)
    (hc.inv₀ fun x => (hpos x).ne') (fun x => by rw [hrec, mul_inv]) (by simp [h0]) (fun x s => by
      rw [← mul_inv, sub_nonneg, inv_pow]
      exact inv_anti₀ (mul_pos (hpos _) (hpos _)) (by linarith [h x s]))
  have := hF x
  rw [Real.inv_rpow (inv_pos.1 ha).le] at this
  exact inv_injective this

/-- For `a^x` the Cassini expression vanishes for every step. -/
theorem rpow_cassini {a : ℝ} (ha : 0 < a) (x s : ℝ) :
    a ^ (x + s) * a ^ (x - s) - (a ^ x) ^ 2 = 0 := by
  rw [← Real.rpow_add ha, sq, ← Real.rpow_add ha]; ring_nf

end UniqueRecurrences
