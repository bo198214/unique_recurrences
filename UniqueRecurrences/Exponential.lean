/-
# Entire solutions of `F(z+1) = a F(z)`, `F(0) = 1`

Main results (`a = exp b`, strip `l ≤ Re z < l + 1` of width one):
* `ExpEntire.eq_exp`: growth `o(exp ((2π - |Im b|) |Im z|))` forces `F z = exp (b z)`;
  `exp_sharp`: the exponent cannot be reached;
* `ExpEntire.eq_cpow_of_pi`: growth `o(exp (π |Im z|))` forces the principal power `a^z`, and is
  possible only if `a` is not a negative real number;
* `ExpEntire.eq_cpow_of_bounded`: a bounded solution exists only for `a > 0`, and it is `a^z`;
* `ExpEntire.exists_eq_exp_of_doubling`: `F(2z) = F(z)^2` forces `F z = exp (c z)`, without any growth
  condition; if `F` is also real on `ℝ`, then `a > 0` and `F z = a^z`.
-/
import UniqueRecurrences.PeriodicStrip

open Complex

namespace UniqueRecurrences

/-- Entire functions satisfying `F(z+1) = a F(z)` on all of `ℂ`. -/
structure ExpEntire (a : ℂ) (F : ℂ → ℂ) : Prop where
  diff : Differentiable ℂ F
  recur : ∀ z, F (z + 1) = a * F z

lemma norm_exp_mul (c z : ℂ) : ‖exp (c * z)‖ = Real.exp (c.re * z.re - c.im * z.im) := by
  rw [norm_exp, mul_re]

/-- On a strip of width one, `exp (c z)` is `O(exp (|Im c| |Im z|))`. -/
lemma norm_exp_mul_le (c : ℂ) {l : ℝ} {z : ℂ} (h0 : l ≤ z.re) (h1 : z.re < l + 1) :
    ‖exp (c * z)‖ ≤ Real.exp (|c.re| * (|l| + 1)) * Real.exp (|c.im| * |z.im|) := by
  rw [norm_exp_mul, ← Real.exp_add]
  apply Real.exp_le_exp.2
  have h2 : |z.re| ≤ |l| + 1 :=
    abs_le.2 ⟨by linarith [neg_abs_le l], by linarith [le_abs_self l]⟩
  have h3 : c.re * z.re ≤ |c.re| * (|l| + 1) :=
    (le_abs_self _).trans (by rw [abs_mul]; gcongr)
  have h4 : -(c.im * z.im) ≤ |c.im| * |z.im| := by rw [← abs_mul]; exact neg_le_abs _
  linarith

/-! ### Structure of solutions -/

/-- Every solution is a periodic function times `exp (b z)`, for any logarithm `b` of `a`. -/
theorem ExpEntire.exists_periodic {b : ℂ} {F : ℂ → ℂ} (hF : ExpEntire (exp b) F) :
    ∃ P : ℂ → ℂ, Differentiable ℂ P ∧ (∀ z, P (z + 1) = P z) ∧
      (∀ z, P z = F z * exp (-b * z)) ∧ ∀ z, F z = P z * exp (b * z) := by
  have hd := hF.diff
  refine ⟨fun z => F z * exp (-b * z), by fun_prop, fun z => ?_, fun _ => rfl, fun z => ?_⟩
  · have e : exp b * exp (-b * (z + 1)) = exp (-b * z) := by rw [← exp_add]; ring_nf
    simp only [hF.recur]
    linear_combination F z * e
  · have e : exp (-b * z) * exp (b * z) = 1 := by rw [← exp_add]; simp
    simp only
    linear_combination -F z * e

/-- Conversely, every periodic function gives a solution. -/
theorem expEntire_of_periodic (b : ℂ) {P : ℂ → ℂ} (hP : Differentiable ℂ P)
    (hper : ∀ z, P (z + 1) = P z) : ExpEntire (exp b) fun z => P z * exp (b * z) := by
  refine ⟨by fun_prop, fun z => ?_⟩
  simp only [hper, mul_add, mul_one, exp_add]; ring

lemma expEntire_exp (b : ℂ) : ExpEntire (exp b) fun z => exp (b * z) := by
  simpa using expEntire_of_periodic b (P := fun _ => 1) (by fun_prop) (fun _ => rfl)

lemma ExpEntire.ne_zero {a : ℂ} {F : ℂ → ℂ} (hF : ExpEntire a F) (h0 : F 0 = 1) : a ≠ 0 := by
  rintro rfl
  have := hF.recur (-1)
  simp [h0] at this

theorem ExpEntire.apply_natCast {a : ℂ} {F : ℂ → ℂ} (hF : ExpEntire a F) (h0 : F 0 = 1) (n : ℕ) :
    F n = a ^ n := by
  induction n with
  | zero => simpa using h0
  | succ n ih => push_cast; rw [hF.recur, ih, pow_succ']

/-! ### Uniqueness by growth on one strip -/

/-- **Uniqueness.** Growth `o(exp ((2π - |Im b|) |Im z|))` on one strip of width one forces
`F z = exp (b z)`. -/
theorem ExpEntire.eq_exp {b : ℂ} {F : ℂ → ℂ} (hF : ExpEntire (exp b) F) (h0 : F 0 = 1) {l : ℝ}
    (hG : StripLittleO l (2 * Real.pi - |b.im|) F) (z : ℂ) : F z = exp (b * z) := by
  obtain ⟨P, dP, pP, eP, eF⟩ := hF.exists_periodic
  have hc : P z = P 0 := by
    refine periodic_eq_const_of_strip dP pP l (fun ε hε => ?_) z 0
    set K := Real.exp (|(-b).re| * (|l| + 1)) with hK
    have hK0 : 0 < K := Real.exp_pos _
    obtain ⟨Y, hY⟩ := hG (ε / K) (by positivity)
    refine ⟨Y, fun w w0 w1 hw => ?_⟩
    rw [eP, norm_mul]
    calc _ ≤ ε / K * Real.exp ((2 * Real.pi - |b.im|) * |w.im|)
          * (K * Real.exp (|(-b).im| * |w.im|)) :=
        mul_le_mul (hY w w0 w1 hw) (norm_exp_mul_le (-b) w0 w1) (norm_nonneg _) (by positivity)
      _ = ε * (Real.exp ((2 * Real.pi - |b.im|) * |w.im|) * Real.exp (|b.im| * |w.im|)) := by
        rw [neg_im, abs_neg]; field_simp
      _ = _ := by rw [← Real.exp_add]; ring_nf
  have hP0 : P 0 = 1 := by simp [eP, h0]
  rw [eF, hc, hP0, one_mul]

/-- For `|Im b| < π` the function `exp (b z)` satisfies the growth condition of `eq_exp`. -/
theorem exp_stripLittleO {b : ℂ} (hb : |b.im| < Real.pi) (l : ℝ) :
    StripLittleO l (2 * Real.pi - |b.im|) fun z => exp (b * z) :=
  .of_bound (by linarith) fun _ h0 h1 => norm_exp_mul_le b h0 h1

/-- **Sharpness.** With `O` instead of `o` there is a second normalised solution. -/
theorem exp_sharp {b : ℂ} (hb : |b.im| ≤ 2 * Real.pi) (l : ℝ) :
    ∃ F : ℂ → ℂ, ExpEntire (exp b) F ∧ F 0 = 1 ∧ (F ≠ fun z => exp (b * z)) ∧
      ∃ C : ℝ, ∀ z : ℂ, l ≤ z.re → z.re < l + 1 →
        ‖F z‖ ≤ C * Real.exp ((2 * Real.pi - |b.im|) * |z.im|) := by
  obtain ⟨c, hc, hne, him⟩ : ∃ c : ℂ, exp c = exp b ∧ c - b ≠ 0 ∧ exp ((c - b) * (1 / 2)) = -1 ∧
      |c.im| = 2 * Real.pi - |b.im| := by
    have hpi := Real.pi_pos
    rcases le_total 0 b.im with h | h
    · refine ⟨b - 2 * Real.pi * I, ?_, ?_, ?_, ?_⟩
      · rw [exp_sub, exp_two_pi_mul_I, div_one]
      · simp [Real.pi_ne_zero]
      · rw [show (b - 2 * Real.pi * I - b) * (1 / 2) = -(Real.pi * I) by ring, exp_neg, exp_pi_mul_I]
        norm_num
      · rw [abs_of_nonneg h] at hb ⊢
        have : (b - 2 * Real.pi * I).im = b.im - 2 * Real.pi := by simp
        rw [this, abs_of_nonpos (by linarith)]; ring
    · refine ⟨b + 2 * Real.pi * I, ?_, ?_, ?_, ?_⟩
      · rw [exp_add, exp_two_pi_mul_I, mul_one]
      · simp [Real.pi_ne_zero]
      · rw [show (b + 2 * Real.pi * I - b) * (1 / 2) = Real.pi * I by ring, exp_pi_mul_I]
      · rw [abs_of_nonpos h] at hb ⊢
        have : (b + 2 * Real.pi * I).im = b.im + 2 * Real.pi := by simp
        rw [this, abs_of_nonneg (by linarith)]; ring
  refine ⟨fun z => exp (c * z), hc ▸ expEntire_exp c, by simp, fun h => ?_,
    Real.exp (|c.re| * (|l| + 1)), fun z h0 h1 => him.2 ▸ norm_exp_mul_le c h0 h1⟩
  have h1 := congrFun h (1 / 2)
  have h2 : exp (c * (1 / 2)) = exp ((c - b) * (1 / 2)) * exp (b * (1 / 2)) := by
    rw [← exp_add]; ring_nf
  rw [h2, him.1] at h1
  exact exp_ne_zero (b * (1 / 2)) (by linear_combination (-1 / 2 : ℂ) * h1)

/-! ### The principal power -/

/-- `eq_exp` for the principal logarithm. -/
theorem ExpEntire.eq_cpow {a : ℂ} {F : ℂ → ℂ} (hF : ExpEntire a F) (h0 : F 0 = 1) {l : ℝ}
    (hG : StripLittleO l (2 * Real.pi - |a.arg|) F) (z : ℂ) : F z = a ^ z := by
  have ha := hF.ne_zero h0
  rw [cpow_def_of_ne_zero ha]
  refine ExpEntire.eq_exp (b := log a) (by rwa [exp_log ha]) h0 (l := l) ?_ z
  rwa [log_im]

private lemma norm_cpow_line {a : ℂ} (ha : a ≠ 0) (l y : ℝ) :
    ‖a ^ ((l : ℂ) + y * I)‖ = Real.exp ((log a).re * l - a.arg * y) := by
  rw [cpow_def_of_ne_zero ha, norm_exp_mul, log_im]; simp

/-- **One growth condition for all `a`.** A normalised solution of growth `o(exp (π |Im z|))` on a
strip of width one exists only if `a` is not a negative real number, and it is the principal
power `a^z`. -/
theorem ExpEntire.eq_cpow_of_pi {a : ℂ} {F : ℂ → ℂ} (hF : ExpEntire a F) (h0 : F 0 = 1) {l : ℝ}
    (hG : StripLittleO l Real.pi F) : a ∈ slitPlane ∧ ∀ z, F z = a ^ z := by
  have ha := hF.ne_zero h0
  have hF' := hF.eq_cpow h0 (l := l) (hG.mono (by linarith [abs_arg_le_pi a]))
  refine ⟨mem_slitPlane_iff_arg.2 ⟨fun hpi => ?_, ha⟩, hF'⟩
  set K := Real.exp ((log a).re * l) with hK
  have hK0 : 0 < K := Real.exp_pos _
  obtain ⟨Y, hY⟩ := hG (K / 2) (by positivity)
  set t := max Y 0 with ht
  have ht0 : 0 ≤ t := le_max_right _ _
  have e2 : |((l : ℂ) + (-t : ℝ) * I).im| = t := by simp [abs_of_nonneg ht0]
  have h := hY ((l : ℂ) + (-t : ℝ) * I) (by simp) (by simp) (by rw [e2]; exact le_max_left _ _)
  rw [hF', norm_cpow_line ha, hpi] at h
  have e : (log a).re * l - Real.pi * -t = (log a).re * l + Real.pi * t := by ring
  rw [e, e2, Real.exp_add, ← hK] at h
  nlinarith [mul_pos hK0 (Real.exp_pos (Real.pi * t))]

/-- Conversely the principal power has this growth if `a` is not a negative real number. -/
theorem cpow_stripLittleO {a : ℂ} (ha : a ∈ slitPlane) (l : ℝ) :
    ExpEntire a (fun z => a ^ z) ∧ StripLittleO l Real.pi fun z => a ^ z := by
  obtain ⟨h1, h2⟩ := mem_slitPlane_iff_arg.1 ha
  have hlt : |(log a).im| < Real.pi := by
    rw [log_im, abs_lt]; exact ⟨neg_pi_lt_arg a, lt_of_le_of_ne (arg_le_pi a) h1⟩
  have e : (fun z => a ^ z) = fun z => exp (log a * z) := by
    funext z; rw [cpow_def_of_ne_zero h2]
  rw [e]
  refine ⟨?_, .of_bound hlt fun _ h0 h1 => norm_exp_mul_le _ h0 h1⟩
  have := expEntire_exp (log a)
  rwa [exp_log h2] at this

/-- **Analogue of Wielandt's theorem.** If a normalised solution is bounded on one strip of width
one, then `a` is a positive real number and `F z = a^z`. -/
theorem ExpEntire.eq_cpow_of_bounded {a : ℂ} {F : ℂ → ℂ} (hF : ExpEntire a F) (h0 : F 0 = 1)
    {l C : ℝ} (hb : ∀ z : ℂ, l ≤ z.re → z.re < l + 1 → ‖F z‖ ≤ C) :
    ∃ r : ℝ, 0 < r ∧ a = r ∧ ∀ z, F z = (r : ℂ) ^ z := by
  have ha := hF.ne_zero h0
  have hF' := (hF.eq_cpow_of_pi h0 (.of_bounded Real.pi_pos hb)).2
  have harg : a.arg = 0 := by
    by_contra hne
    set K := (log a).re * l
    have h := hb ((l : ℂ) + ((K - C) / a.arg : ℝ) * I) (by simp) (by simp)
    rw [hF', norm_cpow_line ha, mul_div_cancel₀ _ hne] at h
    linarith [Real.add_one_le_exp (K - (K - C))]
  have hr : a = (‖a‖ : ℝ) := by
    have := norm_mul_exp_arg_mul_I a
    rw [harg] at this
    simpa using this.symm
  exact ⟨‖a‖, norm_pos_iff.2 ha, hr, fun z => by rw [hF', ← hr]⟩

/-- For `a > 0` the power `a^z` is bounded on every vertical strip. -/
theorem cpow_bounded {r : ℝ} (hr : 0 < r) (l : ℝ) :
    ∃ C : ℝ, ∀ z : ℂ, l ≤ z.re → z.re < l + 1 → ‖(r : ℂ) ^ z‖ ≤ C := by
  refine ⟨Real.exp (|Real.log r| * (|l| + 1)), fun z h0 h1 => ?_⟩
  rw [cpow_def_of_ne_zero (by exact_mod_cast hr.ne'), ← ofReal_log hr.le]
  simpa using norm_exp_mul_le (Real.log r) h0 h1

/-! ### The doubling formula -/

/-- An entire function with `F(0) = 1` and `F(2z) = F(z)^2` is `exp (c z)`. -/
theorem exists_eq_exp_of_doubling {F : ℂ → ℂ} (hd : Differentiable ℂ F) (h0 : F 0 = 1)
    (h2 : ∀ z, F (2 * z) = F z ^ 2) : ∃ c : ℂ, ∀ z, F z = exp (c * z) := by
  have hlim : ∀ z : ℂ, Filter.Tendsto (fun n : ℕ => z / 2 ^ n) Filter.atTop (nhds 0) := by
    intro z
    have := (tendsto_pow_atTop_nhds_zero_of_norm_lt_one (x := (1 / 2 : ℂ)) (by norm_num)).const_mul z
    simpa [div_eq_mul_inv] using this
  -- no zeros
  have hne : ∀ z, F z ≠ 0 := by
    intro z hz
    have hn : ∀ n : ℕ, F (z / 2 ^ n) = 0 := by
      intro n
      induction n with
      | zero => simpa using hz
      | succ n ih =>
        have h := h2 (z / 2 ^ (n + 1))
        rw [show 2 * (z / 2 ^ (n + 1)) = z / 2 ^ n by field_simp; ring, ih] at h
        exact pow_eq_zero_iff (two_ne_zero) |>.1 h.symm
    have := (hd.continuous.tendsto 0).comp (hlim z)
    have h' : Filter.Tendsto (fun _ : ℕ => (0 : ℂ)) Filter.atTop (nhds (F 0)) :=
      this.congr fun n => by simp [hn n]
    have := tendsto_nhds_unique h' tendsto_const_nhds
    rw [h0] at this
    exact one_ne_zero this
  -- the logarithmic derivative is invariant under doubling
  have hdc : Continuous (deriv F) := (hd.contDiff (n := 1)).continuous_deriv le_rfl
  have hder : ∀ z, deriv F (2 * z) = F z * deriv F z := by
    intro z
    have e1 : HasDerivAt (fun w => F (2 * w)) (deriv F (2 * z) * (2 * 1)) z :=
      (hd (2 * z)).hasDerivAt.comp z ((hasDerivAt_id z).const_mul 2)
    have e2 : HasDerivAt (fun w => F w ^ 2) (2 * F z ^ 1 * deriv F z) z := by
      simpa using (hd z).hasDerivAt.fun_pow 2
    have e3 := e1.unique ((funext h2 : (fun w => F (2 * w)) = fun w => F w ^ 2) ▸ e2)
    linear_combination (1 / 2 : ℂ) * e3
  have hinv : ∀ z, deriv F z / F z = deriv F 0 := by
    intro z
    have hn : ∀ n : ℕ, deriv F (z / 2 ^ n) / F (z / 2 ^ n) = deriv F z / F z := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [← ih]
        have e : z / 2 ^ n = 2 * (z / 2 ^ (n + 1)) := by field_simp; ring
        have hw := hne (z / 2 ^ (n + 1))
        rw [e, hder, h2]
        field_simp
    have hq : Continuous fun w => deriv F w / F w := hdc.div hd.continuous hne
    have := (hq.tendsto 0).comp (hlim z)
    have h' : Filter.Tendsto (fun _ : ℕ => deriv F z / F z) Filter.atTop
        (nhds (deriv F 0 / F 0)) := this.congr hn
    simpa [h0] using tendsto_nhds_unique tendsto_const_nhds h'
  set c := deriv F 0
  refine ⟨c, fun z => ?_⟩
  have hconst : ∀ z, HasDerivAt (fun w => F w * exp (-c * w)) 0 z := by
    intro z
    have e1 : HasDerivAt (fun w => exp (-c * w)) (exp (-c * z) * (-c * 1)) z :=
      ((hasDerivAt_id z).const_mul (-c)).cexp
    have e2 := (hd z).hasDerivAt.mul e1
    have e3 : deriv F z = c * F z := by rw [← hinv z, div_mul_cancel₀ _ (hne z)]
    convert e2 using 1
    rw [e3]; ring
  have h := is_const_of_deriv_eq_zero (fun z => (hconst z).differentiableAt)
    (fun z => (hconst z).deriv) z 0
  simp only [h0, mul_zero, exp_zero, mul_one] at h
  have e : exp (-c * z) * exp (c * z) = 1 := by rw [← exp_add]; simp
  linear_combination exp (c * z) * h - F z * e

/-- The doubling formula selects the branches `exp (c z)`, `exp c = a`. -/
theorem ExpEntire.exists_eq_exp_of_doubling {a : ℂ} {F : ℂ → ℂ} (hF : ExpEntire a F)
    (h0 : F 0 = 1) (h2 : ∀ z, F (2 * z) = F z ^ 2) : ∃ c : ℂ, exp c = a ∧ ∀ z, F z = exp (c * z) := by
  obtain ⟨c, hc⟩ := UniqueRecurrences.exists_eq_exp_of_doubling hF.diff h0 h2
  refine ⟨c, ?_, hc⟩
  have := hF.recur 0
  rw [zero_add, h0, mul_one, hc, mul_one] at this
  exact this

/-- **Doubling formula and reality**, without any growth condition: then `a > 0` and `F z = a^z`. -/
theorem ExpEntire.eq_cpow_of_doubling_real {a : ℂ} {F : ℂ → ℂ} (hF : ExpEntire a F)
    (h0 : F 0 = 1) (h2 : ∀ z, F (2 * z) = F z ^ 2) (hr : ∀ x : ℝ, (F x).im = 0) :
    ∃ r : ℝ, 0 < r ∧ a = r ∧ ∀ z, F z = (r : ℂ) ^ z := by
  obtain ⟨c, hc, h⟩ := hF.exists_eq_exp_of_doubling h0 h2
  have him : c.im = 0 := by
    by_contra hne
    have h1 := hr (Real.pi / 2 / c.im)
    rw [h, exp_im] at h1
    have e : (c * ((Real.pi / 2 / c.im : ℝ) : ℂ)).im = Real.pi / 2 := by
      rw [im_mul_ofReal]; field_simp
    rw [e, Real.sin_pi_div_two, mul_one] at h1
    exact (Real.exp_pos _).ne' h1
  have hcr : c = (c.re : ℂ) := by apply Complex.ext <;> simp [him]
  refine ⟨Real.exp c.re, Real.exp_pos _, by rw [← hc, ofReal_exp, ← hcr], fun z => ?_⟩
  rw [cpow_def_of_ne_zero (by exact_mod_cast (Real.exp_pos _).ne'), ← ofReal_log (Real.exp_pos _).le,
    Real.log_exp, ← hcr, h]

end UniqueRecurrences
