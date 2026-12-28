/-
# `F(z+1) = -r F(z)`, `F(0) = 1`, for `r > 0`

Here the same ambiguity `cos πz + τ sin πz` appears as in the Fibonacci case.
* `ExpEntire.eq_negSol`: growth `o(exp (3π |Im z|))` on one strip leaves the family `negSol r τ`;
* bounded for `Im z ≥ 0`: `τ = i`, the principal power `(-r)^z`;
* real on `ℝ` and `|F x| ≤ r^x`: `τ = 0`, that is `r^z cos πz`.
-/
import UniqueRecurrences.Exponential
import UniqueRecurrences.Selection

open Complex

namespace UniqueRecurrences

/-- The family of solutions `r^z (cos πz + τ sin πz)` of `F(z+1) = -r F(z)`. -/
noncomputable def negSol (r : ℝ) (τ z : ℂ) : ℂ :=
  (r : ℂ) ^ z * (cos (Real.pi * z) + τ * sin (Real.pi * z))

lemma ofReal_cpow_eq {r : ℝ} (hr : 0 < r) (z : ℂ) : (r : ℂ) ^ z = exp (Real.log r * z) := by
  rw [cpow_def_of_ne_zero (by exact_mod_cast hr.ne'), ← ofReal_log hr.le]

theorem negSol_expEntire {r : ℝ} (hr : 0 < r) (τ : ℂ) : ExpEntire (-r) (negSol r τ) := by
  have e : negSol r τ = fun z => exp (Real.log r * z)
      * (cos (Real.pi * z) + τ * sin (Real.pi * z)) := by
    funext z; rw [negSol, ofReal_cpow_eq hr]
  rw [e]
  refine ⟨by fun_prop, fun z => ?_⟩
  simp only [cos_pi_add_one, sin_pi_add_one]
  rw [show (Real.log r * (z + 1) : ℂ) = Real.log r * z + Real.log r by ring, exp_add,
    ← ofReal_exp (Real.log r), Real.exp_log hr]; ring

@[simp] theorem negSol_zero (r : ℝ) (τ : ℂ) : negSol r τ 0 = 1 := by simp [negSol]

/-- **One-parameter theorem** for negative `a = -r`. -/
theorem ExpEntire.eq_negSol {r : ℝ} (hr : 0 < r) {F : ℂ → ℂ} (hF : ExpEntire (-r) F) (h0 : F 0 = 1)
    {l : ℝ} (hG : StripLittleO l (3 * Real.pi) F) : ∃ τ : ℂ, F = negSol r τ := by
  set b : ℂ := Real.log r - Real.pi * I with hb
  have hbre : (-b).re = -Real.log r := by simp [hb]
  have hbim : (-b).im = Real.pi := by simp [hb]
  have hexp : exp b = -r := by
    rw [hb, exp_sub, ← ofReal_exp, Real.exp_log hr, exp_pi_mul_I]; ring
  obtain ⟨P, dP, pP, eP, eF⟩ := ExpEntire.exists_periodic (b := b) (by rwa [hexp])
  set K := Real.exp (|Real.log r| * (|l| + 1)) with hK
  have hK0 : 0 < K := Real.exp_pos _
  have base : ∀ ε > 0, ∃ Y : ℝ, ∀ z : ℂ, l ≤ z.re → z.re < l + 1 → Y ≤ |z.im| →
      ‖P z‖ ≤ ε * Real.exp (3 * Real.pi * |z.im| - Real.pi * z.im) := by
    intro ε hε
    obtain ⟨Y, hY⟩ := hG (ε / K) (by positivity)
    refine ⟨Y, fun z z0 z1 hz => ?_⟩
    have h2 : |z.re| ≤ |l| + 1 :=
      abs_le.2 ⟨by linarith [neg_abs_le l], by linarith [le_abs_self l]⟩
    have h3 : ‖exp (-b * z)‖ ≤ K * Real.exp (-(Real.pi * z.im)) := by
      rw [norm_exp_mul, hbre, hbim, hK, ← Real.exp_add, sub_eq_add_neg]
      apply Real.exp_le_exp.2
      have : -Real.log r * z.re ≤ |Real.log r| * (|l| + 1) :=
        (le_abs_self _).trans (by rw [abs_mul, abs_neg]; gcongr)
      linarith
    rw [eP, norm_mul]
    calc _ ≤ ε / K * Real.exp (3 * Real.pi * |z.im|) * (K * Real.exp (-(Real.pi * z.im))) :=
          mul_le_mul (hY z z0 z1 hz) h3 (norm_nonneg _) (by positivity)
      _ = ε * (Real.exp (3 * Real.pi * |z.im|) * Real.exp (-(Real.pi * z.im))) := by field_simp
      _ = _ := by rw [← Real.exp_add, sub_eq_add_neg]
  obtain ⟨q, hq⟩ := periodic_eq_sum_of_strip dP pP l 1
    (by
      intro ε hε
      obtain ⟨Y, hY⟩ := base ε hε
      refine ⟨max Y 0, fun z z0 z1 hz => ?_⟩
      have hi : 0 ≤ z.im := (le_max_right _ _).trans hz
      have := hY z z0 z1 (by rw [abs_of_nonneg hi]; exact (le_max_left _ _).trans hz)
      rw [abs_of_nonneg hi] at this
      convert this using 3; ring)
    (by
      intro ε hε
      obtain ⟨Y, hY⟩ := base ε hε
      refine ⟨max Y 0, fun z z0 z1 hz => ?_⟩
      have hi : z.im ≤ 0 := by linarith [(le_max_right Y 0).trans hz]
      have := hY z z0 z1 (by rw [abs_of_nonpos hi]; exact (le_max_left _ _).trans hz)
      rw [abs_of_nonpos hi] at this
      convert this using 3; push_cast; ring)
  have hq' : ∀ z, P z = q 0 + q 1 * exp (2 * Real.pi * I * z) := fun z => by
    simpa [Finset.sum_range_succ] using hq z
  have h1 : q 0 + q 1 = 1 := by
    have := eF 0
    rw [h0, hq'] at this
    simpa using this.symm
  refine ⟨I * (q 1 - q 0), funext fun z => ?_⟩
  have e1 : exp (b * z) = exp (Real.log r * z) * exp (-(Real.pi * I * z)) := by
    rw [← exp_add, hb]; ring_nf
  have e2 : exp (2 * Real.pi * I * z) * exp (-(Real.pi * I * z)) = exp (Real.pi * I * z) := by
    rw [← exp_add]; ring_nf
  have h2 := cos_add_sin_eq (q 0) (q 1) z
  rw [h1, one_mul] at h2
  rw [negSol, ofReal_cpow_eq hr, eF, hq', e1, ← h2]
  linear_combination q 1 * exp (Real.log r * z) * e2

/-- Every member of the family has growth `O(exp (π |Im z|))`, hence satisfies the hypothesis of
`eq_negSol`. -/
theorem negSol_stripLittleO {r : ℝ} (hr : 0 < r) (τ : ℂ) (l : ℝ) :
    StripLittleO l (3 * Real.pi) (negSol r τ) := by
  set u := (1 + I * τ) / 2
  set v := (1 - I * τ) / 2
  have e : ∀ z, negSol r τ z = u * exp ((Real.log r - Real.pi * I) * z)
      + v * exp ((Real.log r + Real.pi * I) * z) := by
    intro z
    have h := cos_add_sin_eq u v z
    have h1 : exp ((Real.log r - Real.pi * I) * z)
        = exp (Real.log r * z) * exp (-(Real.pi * I * z)) := by rw [← exp_add]; ring_nf
    have h2 : exp ((Real.log r + Real.pi * I) * z)
        = exp (Real.log r * z) * exp (Real.pi * I * z) := by rw [← exp_add]; ring_nf
    rw [negSol, ofReal_cpow_eq hr, h1, h2]
    linear_combination -exp (Real.log r * z) * h
      + exp (Real.log r * z) * τ * sin (Real.pi * z) * I_sq
  refine .of_bound (c' := Real.pi) (C := (‖u‖ + ‖v‖) * Real.exp (|Real.log r| * (|l| + 1)))
    (by linarith [Real.pi_pos]) fun z h0 h1 => ?_
  have n1 := norm_exp_mul_le (Real.log r - Real.pi * I) h0 h1
  have n2 := norm_exp_mul_le (Real.log r + Real.pi * I) h0 h1
  simp only [sub_re, add_re, sub_im, add_im, ofReal_re, ofReal_im, mul_re, mul_im, I_re, I_im,
    mul_zero, mul_one, sub_zero, add_zero, zero_sub, zero_add, abs_neg,
    abs_of_pos Real.pi_pos] at n1 n2
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul]
  calc _ ≤ ‖u‖ * _ + ‖v‖ * _ := add_le_add (mul_le_mul_of_nonneg_left n1 (norm_nonneg _))
        (mul_le_mul_of_nonneg_left n2 (norm_nonneg _))
    _ = _ := by ring

/-! ### Singling out one solution -/

/-- `τ = i` is the principal power. -/
theorem negSol_I {r : ℝ} (hr : 0 < r) (z : ℂ) : negSol r I z = (-r : ℂ) ^ z := by
  have hne : (-r : ℂ) ≠ 0 := by simpa using hr.ne'
  have hl : log (-r : ℂ) = Real.log r + Real.pi * I := by
    rw [log, ← ofReal_neg, arg_ofReal_of_neg (by linarith), norm_real, norm_neg,
      Real.norm_of_nonneg hr.le]
  rw [negSol, cpow_def_of_ne_zero hne, hl, ofReal_cpow_eq hr, add_mul, exp_add,
    show (Real.pi * I * z : ℂ) = (Real.pi * z) * I by ring, exp_mul_I]
  ring

/-- **Boundedness in the upper half strip** selects the principal power. -/
theorem ExpEntire.eq_cpow_neg_of_bounded_upper {r : ℝ} (hr : 0 < r) {F : ℂ → ℂ}
    (hF : ExpEntire (-r) F) (h0 : F 0 = 1) {l : ℝ} (hG : StripLittleO l (3 * Real.pi) F)
    {M : ℝ} (hb : ∀ y : ℝ, 0 ≤ y → ‖F (y * I)‖ ≤ M) (z : ℂ) : F z = (-r : ℂ) ^ z := by
  obtain ⟨τ, rfl⟩ := hF.eq_negSol hr h0 hG
  suffices h : τ = I by rw [h, negSol_I hr]
  have := coeff_zero (u := (1 + I * τ) / 2) (v := (1 - I * τ) / 2) (M := M) (by
    intro s hs
    have h1 := hb (s / Real.pi) (by positivity)
    have h2 := cos_add_sin_eq ((1 + I * τ) / 2) ((1 - I * τ) / 2) ((s / Real.pi : ℝ) * I)
    have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    have e1 : (Real.pi * I * ((s / Real.pi : ℝ) * I) : ℂ) = ((-s : ℝ) : ℂ) := by
      push_cast; field_simp; linear_combination (s : ℂ) * I_sq
    have e2 : -((-s : ℝ) : ℂ) = (s : ℂ) := by push_cast; ring
    rw [e1, e2, ← ofReal_exp, ← ofReal_exp] at h2
    rw [h2]
    rw [negSol, norm_mul, ofReal_cpow_eq hr, norm_exp_mul] at h1
    simp only [ofReal_re, ofReal_im, mul_re, mul_im, I_re, I_im, mul_zero, mul_one, zero_mul,
      sub_self, add_zero, Real.exp_zero, one_mul] at h1
    refine le_of_eq_of_le (congrArg norm ?_) h1
    linear_combination (-τ * sin (Real.pi * ((s / Real.pi : ℝ) * I))) * I_sq)
  linear_combination (-2 * I) * this + τ * I_sq

/-- Without reality, `|F x| ≤ r^x` leaves the segment between the two branches. -/
theorem negSol_le_iff {r : ℝ} (hr : 0 < r) (τ : ℂ) :
    (∀ x : ℝ, ‖negSol r τ x‖ ≤ r ^ x) ↔ ∃ s : ℝ, |s| ≤ 1 ∧ τ = s * I := by
  rw [← cassini_le_one_iff]
  refine forall_congr' fun x => ?_
  have hp : 0 < r ^ x := Real.rpow_pos_of_pos hr x
  rw [cassini_fibSol, negSol, norm_mul, ← ofReal_cpow hr.le, norm_real, Real.norm_of_nonneg hp.le]
  exact mul_le_iff_le_one_right hp

/-- **Selection of the real solution.** Real on `ℝ` and `|F x| ≤ r^x`, an inequality which is an
equality at the integers, forces `F z = r^z cos πz`. -/
theorem ExpEntire.eq_negSol_zero {r : ℝ} (hr : 0 < r) {F : ℂ → ℂ} (hF : ExpEntire (-r) F)
    (h0 : F 0 = 1) {l : ℝ} (hG : StripLittleO l (3 * Real.pi) F)
    (hreal : ∀ x : ℝ, (F x).im = 0) (hle : ∀ x : ℝ, ‖F x‖ ≤ r ^ x) (z : ℂ) :
    F z = (r : ℂ) ^ z * cos (Real.pi * z) := by
  obtain ⟨τ, rfl⟩ := hF.eq_negSol hr h0 hG
  obtain ⟨s, -, hs⟩ := (negSol_le_iff hr τ).1 hle
  have h := hreal (1 / 2)
  have e : negSol r τ ((1 / 2 : ℝ) : ℂ) = ((r ^ (1 / 2 : ℝ) : ℝ) : ℂ) * τ := by
    rw [negSol, ← ofReal_cpow hr.le]
    push_cast
    rw [mul_one_div, cos_pi_div_two, sin_pi_div_two]; ring
  rw [e, im_ofReal_mul, hs] at h
  have h2 : s = 0 := by simpa [(Real.rpow_pos_of_pos hr _).ne'] using h
  simp [negSol, hs, h2]

/-- The selected solution does satisfy both conditions. -/
theorem negSol_zero_conditions {r : ℝ} (hr : 0 < r) (x : ℝ) :
    (negSol r 0 x).im = 0 ∧ ‖negSol r 0 x‖ ≤ r ^ x := by
  refine ⟨?_, (negSol_le_iff hr 0).2 ⟨0, by simp, by simp⟩ x⟩
  rw [negSol, zero_mul, add_zero, ← ofReal_cpow hr.le, ← ofReal_mul, ← ofReal_cos, ← ofReal_mul,
    ofReal_im]

end UniqueRecurrences
