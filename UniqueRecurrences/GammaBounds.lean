/-
# Elementary bounds for the Gamma function on vertical lines and strips

Mathlib has no Stirling formula on vertical lines. For uniqueness theorems the following is enough:
the exact value `|Γ(1+iy)|² = πy / sinh(πy)`, boundedness of `Γ` on `1 ≤ Re z ≤ 2`, and the crude
bound `1/Γ(z) = O(exp (π |Im z|))` there.
-/
import Mathlib

open Complex Set

namespace UniqueRecurrences

theorem norm_Gamma_le {z : ℂ} (hz : 0 < z.re) : ‖Gamma z‖ ≤ Real.Gamma z.re := by
  rw [Gamma_eq_integral hz, Real.Gamma_eq_integral hz, GammaIntegral]
  refine (MeasureTheory.norm_integral_le_integral_norm _).trans_eq ?_
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
  have hx : 0 < x := hx
  simp only [norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
    norm_cpow_eq_rpow_re_of_pos hx, sub_re, one_re]

/-- `Γ` is bounded on the strip `1 ≤ Re z ≤ 2`. -/
theorem exists_norm_Gamma_le :
    ∃ M : ℝ, 0 < M ∧ ∀ z : ℂ, 1 ≤ z.re → z.re ≤ 2 → ‖Gamma z‖ ≤ M := by
  have hc : ContinuousOn Real.Gamma (Icc 1 2) := fun x hx =>
    (Real.differentiableAt_Gamma fun m => by
      have : (0 : ℝ) ≤ m := m.cast_nonneg
      linarith [hx.1]).continuousAt.continuousWithinAt
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  refine ⟨max M 1, by positivity, fun z h1 h2 => (norm_Gamma_le (by linarith)).trans ?_⟩
  exact (le_abs_self _).trans ((hM _ ⟨h1, h2⟩).trans (le_max_left _ _))

theorem norm_sin_le (w : ℂ) : ‖sin w‖ ≤ Real.exp |w.im| := by
  rw [sin, norm_div, norm_mul, norm_I, mul_one]
  have h1 : ‖exp (-w * I)‖ ≤ Real.exp |w.im| := by
    rw [norm_exp_mul_I, neg_im, neg_neg]; exact Real.exp_le_exp.2 (le_abs_self _)
  have h2 : ‖exp (w * I)‖ ≤ Real.exp |w.im| := by
    rw [norm_exp_mul_I]; exact Real.exp_le_exp.2 (neg_le_abs _)
  have h3 := norm_sub_le (exp (-w * I)) (exp (w * I))
  rw [Complex.norm_ofNat, div_le_iff₀ (by norm_num)]
  linarith

/-- Crude bound for `1/Γ`, obtained from the reflection formula. -/
theorem exists_norm_inv_Gamma_le :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, 1 ≤ z.re → z.re ≤ 2 →
      ‖(Gamma z)⁻¹‖ ≤ C * Real.exp (Real.pi * |z.im|) := by
  obtain ⟨M, hM0, hM⟩ := exists_norm_Gamma_le
  have hK : IsCompact (Icc (1 : ℝ) 2 ×ℂ Icc (-1 : ℝ) 1) := isCompact_Icc.reProdIm isCompact_Icc
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn
    differentiable_one_div_Gamma.continuous.continuousOn
  refine ⟨max M B, lt_max_of_lt_left hM0, fun z h1 h2 => ?_⟩
  have hpi := Real.pi_pos
  by_cases hy : |z.im| ≤ 1
  · calc _ ≤ B := hB z ⟨⟨h1, h2⟩, abs_le.1 hy⟩
      _ ≤ max M B := le_max_right _ _
      _ ≤ _ := le_mul_of_one_le_right (hM0.le.trans (le_max_left _ _)) (Real.one_le_exp (by positivity))
  · push Not at hy
    have him : z.im ≠ 0 := by rintro h; simp [h] at hy; linarith
    have n1 : 1 - z ≠ 0 := fun h => him (by simpa using congrArg im h)
    have n2 : 2 - z ≠ 0 := fun h => him (by simpa using congrArg im h)
    have hG : Gamma (3 - z) = (2 - z) * ((1 - z) * Gamma (1 - z)) := by
      rw [← Gamma_add_one _ n1, show 1 - z + 1 = 2 - z by ring, ← Gamma_add_one _ n2]
      congr 1; ring
    have hrefl := Gamma_mul_Gamma_one_sub z
    have hz0 : Gamma z ≠ 0 := Gamma_ne_zero_of_re_pos (by linarith)
    have hz1 : Gamma (1 - z) ≠ 0 := Gamma_ne_zero fun m h => him (by simpa using congrArg im h)
    have hs : sin (Real.pi * z) ≠ 0 := fun h => by
      rw [h, div_zero] at hrefl
      exact mul_ne_zero hz0 hz1 hrefl
    have hpc : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast hpi.ne'
    have hinv : (Gamma z)⁻¹ = Gamma (3 - z) * sin (Real.pi * z) / (Real.pi * ((2 - z) * (1 - z))) := by
      rw [hG, eq_div_iff (by positivity), inv_mul_eq_iff_eq_mul₀ hz0]
      rw [eq_div_iff hs] at hrefl
      linear_combination -(2 - z) * (1 - z) * hrefl
    have b1 : ‖Gamma (3 - z)‖ ≤ M := hM _ (by simp; linarith) (by simp; linarith)
    have b2 : ‖sin (Real.pi * z)‖ ≤ Real.exp (Real.pi * |z.im|) := by
      simpa [abs_mul, abs_of_pos hpi] using norm_sin_le (Real.pi * z)
    have b3 : 1 ≤ ‖1 - z‖ := hy.le.trans (by simpa using abs_im_le_norm (1 - z))
    have b4 : 1 ≤ ‖2 - z‖ := hy.le.trans (by simpa using abs_im_le_norm (2 - z))
    have b5 : 1 ≤ ‖(Real.pi * ((2 - z) * (1 - z)) : ℂ)‖ := by
      rw [norm_mul, norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos hpi]
      exact one_le_mul_of_one_le_of_one_le (by linarith [Real.pi_gt_three])
        (one_le_mul_of_one_le_of_one_le b4 b3)
    rw [hinv, norm_div, norm_mul]
    calc _ ≤ ‖Gamma (3 - z)‖ * ‖sin (Real.pi * z)‖ := div_le_self (by positivity) b5
      _ ≤ max M B * Real.exp (Real.pi * |z.im|) := by
        gcongr
        exact b1.trans (le_max_left _ _)

/-- `|Γ(1+iy)|² sinh(πy) = πy`. -/
theorem norm_Gamma_one_add_mul_I_sq (y : ℝ) :
    ‖Gamma (1 + y * I)‖ ^ 2 * Real.sinh (Real.pi * y) = Real.pi * y := by
  rcases eq_or_ne y 0 with rfl | hy
  · simp
  have hyI : (y * I : ℂ) ≠ 0 := by simp [hy]
  have hs : Real.sinh (Real.pi * y) ≠ 0 := by simp [Real.sinh_eq_zero, hy, Real.pi_ne_zero]
  have hsc : sinh (Real.pi * y : ℂ) ≠ 0 := by exact_mod_cast hs
  have h1 := Gamma_mul_Gamma_one_sub (y * I)
  have h2 : Gamma (1 + y * I) = y * I * Gamma (y * I) := by rw [add_comm, Gamma_add_one _ hyI]
  have h3 : Gamma (1 - y * I) = (starRingEnd ℂ) (Gamma (1 + y * I)) := by
    rw [← Gamma_conj]; congr 1; simp [sub_eq_add_neg]
  have h4 : Gamma (1 + y * I) * (starRingEnd ℂ) (Gamma (1 + y * I)) * sinh (Real.pi * y)
      = Real.pi * y := by
    rw [← h3, h2, mul_assoc (y * I : ℂ), h1, ← mul_assoc, sin_mul_I]
    have hI := I_ne_zero
    rw [mul_div_assoc', div_mul_eq_mul_div, div_eq_iff (mul_ne_zero hsc hI)]
    ring
  rw [mul_conj, normSq_eq_norm_sq] at h4
  exact_mod_cast h4

theorem norm_Gamma_line_abs (y : ℝ) :
    ‖Gamma (1 + y * I)‖ ^ 2 * Real.sinh (Real.pi * |y|) = Real.pi * |y| := by
  have := norm_Gamma_one_add_mul_I_sq y
  rcases abs_cases y with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h]
  · exact this
  · rw [mul_neg, Real.sinh_neg]; linarith

/-- Lower bound for `Γ` on the line `Re z = 1`, with the exact order of magnitude. -/
theorem sqrt_le_norm_Gamma_line (y : ℝ) :
    √|y| ≤ Real.exp (Real.pi / 2 * |y|) * ‖Gamma (1 + y * I)‖ := by
  have h := norm_Gamma_line_abs y
  have hpi := Real.pi_gt_three
  have hs : Real.sinh (Real.pi * |y|) ≤ Real.exp (Real.pi * |y|) / 2 := by
    rw [Real.sinh_eq]; linarith [Real.exp_pos (-(Real.pi * |y|))]
  have he : Real.exp (Real.pi / 2 * |y|) ^ 2 = Real.exp (Real.pi * |y|) := by
    rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  rw [mul_pow, he]
  have h5 : ‖Gamma (1 + y * I)‖ ^ 2 * Real.sinh (Real.pi * |y|)
      ≤ ‖Gamma (1 + y * I)‖ ^ 2 * (Real.exp (Real.pi * |y|) / 2) := by gcongr
  nlinarith [abs_nonneg y]

/-- Upper bound for `Γ` on the line `Re z = 1`, with the exact order of magnitude. -/
theorem norm_Gamma_line_le {y : ℝ} (hy : 1 ≤ |y|) :
    ‖Gamma (1 + y * I)‖ ≤ 4 * √|y| * Real.exp (-(Real.pi / 2 * |y|)) := by
  have h := norm_Gamma_line_abs y
  have hpi := Real.pi_gt_three
  have hs : Real.exp (Real.pi * |y|) / 4 ≤ Real.sinh (Real.pi * |y|) := by
    have h1 : 1 ≤ Real.pi * |y| := by nlinarith
    have h2 := Real.add_one_le_exp (Real.pi * |y|)
    have h3 : Real.exp (-(Real.pi * |y|)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    rw [Real.sinh_eq]; linarith
  have he : Real.exp (-(Real.pi / 2 * |y|)) ^ 2 = (Real.exp (Real.pi * |y|))⁻¹ := by
    rw [← Real.exp_natCast_mul, ← Real.exp_neg]; congr 1; push_cast; ring
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, mul_pow, he, Real.sq_sqrt (abs_nonneg y), ← div_eq_mul_inv,
    le_div_iff₀ (Real.exp_pos _)]
  have h5 : ‖Gamma (1 + y * I)‖ ^ 2 * (Real.exp (Real.pi * |y|) / 4)
      ≤ ‖Gamma (1 + y * I)‖ ^ 2 * Real.sinh (Real.pi * |y|) := by gcongr
  nlinarith [Real.pi_lt_four, abs_nonneg y]

end UniqueRecurrences
