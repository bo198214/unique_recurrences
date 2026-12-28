/-
# Periodic entire functions: a crude bound on a strip and a sharp bound on one line

If a 1-periodic entire function is `O(exp (c |Im z|))` on a strip of width one, for *some* real `c`,
then it is a Laurent polynomial in `q = exp (2π i z)`. For Laurent polynomials it is enough to know the
sharp growth `o(exp (2π |Im z|))` on a single vertical line to conclude that they are constant.
-/
import UniqueRecurrences.PeriodicStrip

open Complex Filter Topology

namespace UniqueRecurrences

/-- A 1-periodic entire function of exponential growth on a strip is a Laurent polynomial in
`exp (2π i z)`. -/
theorem periodic_eq_laurent {P : ℂ → ℂ} (hP : Differentiable ℂ P) (hper : ∀ z, P (z + 1) = P z)
    {l c C : ℝ} (h : ∀ z : ℂ, l ≤ z.re → z.re < l + 1 → ‖P z‖ ≤ C * Real.exp (c * |z.im|)) :
    ∃ (k : ℕ) (p : Polynomial ℂ), p.natDegree ≤ 2 * k ∧
      ∀ z, exp (2 * Real.pi * I * z) ^ k * P z = p.eval (exp (2 * Real.pi * I * z)) := by
  obtain ⟨k, hk⟩ := exists_nat_gt (c / (2 * Real.pi))
  have hpi := Real.pi_pos
  have hck : c < 2 * Real.pi * k := by rwa [div_lt_iff₀' (by positivity)] at hk
  have hnorm : ∀ z : ℂ, ‖exp (2 * Real.pi * I * z) ^ k‖ = Real.exp (-(2 * Real.pi * k * z.im)) := by
    intro z
    rw [norm_pow, norm_exp, ← Real.exp_natCast_mul]
    congr 1
    simp
    ring
  set Q : ℂ → ℂ := fun z => exp (2 * Real.pi * I * z) ^ k * P z with hQ
  have hQd : Differentiable ℂ Q := by fun_prop
  have hQp : ∀ z, Q (z + 1) = Q z := by
    intro z
    simp only [hQ, hper]
    rw [mul_add, mul_one, exp_add, exp_two_pi_mul_I, mul_one]
  have hlo : StripLittleO l (2 * Real.pi * k) P := .of_bound hck h
  obtain ⟨a, ha⟩ := periodic_eq_sum_of_strip hQd hQp l (2 * k) (fun ε hε => by
      obtain ⟨Y, hY⟩ := hlo ε hε
      refine ⟨max Y 0, fun z h0 h1 hy => ?_⟩
      have hi : 0 ≤ z.im := (le_max_right _ _).trans hy
      have := hY z h0 h1 (by rw [abs_of_nonneg hi]; exact (le_max_left _ _).trans hy)
      rw [abs_of_nonneg hi] at this
      simp only [hQ, norm_mul, hnorm]
      calc _ ≤ Real.exp (-(2 * Real.pi * k * z.im)) * (ε * Real.exp (2 * Real.pi * k * z.im)) := by
            gcongr
        _ = ε := by rw [mul_left_comm, ← Real.exp_add]; simp
        _ ≤ _ := le_mul_of_one_le_right hε.le (Real.one_le_exp (by positivity)))
    (fun ε hε => by
      obtain ⟨Y, hY⟩ := hlo ε hε
      refine ⟨max Y 0, fun z h0 h1 hy => ?_⟩
      have hi : 0 ≤ -z.im := (le_max_right _ _).trans hy
      have := hY z h0 h1 (by rw [abs_of_nonpos (by linarith)]; exact (le_max_left _ _).trans hy)
      rw [abs_of_nonpos (by linarith)] at this
      simp only [hQ, norm_mul, hnorm]
      calc _ ≤ Real.exp (-(2 * Real.pi * k * z.im)) * (ε * Real.exp (2 * Real.pi * k * -z.im)) := by
            gcongr
        _ = ε * Real.exp (2 * Real.pi * (2 * k) * -z.im) := by
            rw [mul_left_comm, ← Real.exp_add]; ring_nf
        _ ≤ _ := by
            push_cast
            gcongr
            linarith)
  refine ⟨k, ∑ n ∈ Finset.range (2 * k + 1), Polynomial.monomial n (a n), ?_, fun z => ?_⟩
  · refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun n hn => ?_
    exact (Polynomial.natDegree_monomial_le _).trans (by simpa [Nat.lt_succ_iff] using hn)
  · rw [Polynomial.eval_finsetSum]
    simpa [hQ] using ha z

/-- A polynomial with `p t = o(t^(k-1))` as `t → 0+` is divisible by `X^k`. -/
lemma X_pow_dvd_of_littleO (p : Polynomial ℂ) (k : ℕ)
    (h : ∀ ε > 0, ∀ᶠ t : ℝ in 𝓝[>] 0, t * ‖p.eval (t : ℂ)‖ ≤ ε * t ^ k) :
    Polynomial.X ^ k ∣ p := by
  suffices H : ∀ j ≤ k, Polynomial.X ^ j ∣ p from H k le_rfl
  intro j
  induction j with
  | zero => simp
  | succ j ih =>
    intro hj
    obtain ⟨r, rfl⟩ := ih (by omega)
    rw [pow_succ]
    refine mul_dvd_mul_left _ (Polynomial.X_dvd_iff.2 ?_)
    rw [Polynomial.coeff_zero_eq_eval_zero, ← norm_le_zero_iff]
    have hc : Tendsto (fun t : ℝ => ‖r.eval (t : ℂ)‖) (𝓝[>] 0) (𝓝 ‖r.eval 0‖) := by
      have : Continuous fun t : ℝ => ‖r.eval (t : ℂ)‖ := by fun_prop
      simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
    refine le_of_forall_pos_le_add fun ε hε => ?_
    refine le_of_tendsto hc ?_
    filter_upwards [h ε hε, self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Iio_mem_nhds (zero_lt_one (α := ℝ)))] with t ht h0 h1
    have h0 : 0 < t := h0
    have h1 : t < 1 := h1
    have hp : t ^ k ≤ t ^ (j + 1) := pow_le_pow_of_le_one h0.le h1.le hj
    simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, norm_mul, norm_pow,
      norm_real, Real.norm_eq_abs, abs_of_pos h0] at ht
    have : t ^ (j + 1) * ‖r.eval (t : ℂ)‖ ≤ t ^ (j + 1) * ε := by
      calc _ = t * (t ^ j * ‖r.eval (t : ℂ)‖) := by ring
        _ ≤ ε * t ^ k := ht
        _ ≤ ε * t ^ (j + 1) := by gcongr
        _ = _ := by ring
    simpa using le_of_mul_le_mul_left this (by positivity)

/-- **Strip-and-line lemma.** Let `P` be entire and 1-periodic, with `P z = O(exp (c |Im z|))` on
`l ≤ Re z < l + 1` for some `c`, and `P (x₀ + iy) = o(exp (2π |y|))` on one line. Then `P` is
constant. -/
theorem periodic_eq_const_of_line {P : ℂ → ℂ} (hP : Differentiable ℂ P)
    (hper : ∀ z, P (z + 1) = P z) {l c C : ℝ}
    (h : ∀ z : ℂ, l ≤ z.re → z.re < l + 1 → ‖P z‖ ≤ C * Real.exp (c * |z.im|)) (x₀ : ℝ)
    (hline : ∀ ε > 0, ∃ Y : ℝ, ∀ y : ℝ, Y ≤ |y| →
      ‖P (x₀ + y * I)‖ ≤ ε * Real.exp (2 * Real.pi * |y|)) (z w : ℂ) : P z = P w := by
  -- move the line to `Re z = 0`
  obtain ⟨k, p, hdeg, hp⟩ := periodic_eq_laurent (P := fun z => P (z + x₀)) (by fun_prop)
    (fun z => by rw [← hper (z + x₀)]; ring_nf) (l := l - x₀) (c := c) (C := C) (fun z h0 h1 => by
      simpa using h (z + x₀) (by simp; linarith) (by simp; linarith))
  have hpi := Real.pi_pos
  -- the values of `p` on the positive half-line
  have hval : ∀ t : ℝ, 0 < t →
      p.eval (t : ℂ) = (t : ℂ) ^ k * P (x₀ + (-(Real.log t / (2 * Real.pi)) : ℝ) * I) := by
    intro t ht
    have e : exp (2 * Real.pi * I * ((-(Real.log t / (2 * Real.pi)) : ℝ) * I)) = t := by
      rw [show 2 * Real.pi * I * ((-(Real.log t / (2 * Real.pi)) : ℝ) * I) = ((Real.log t : ℝ) : ℂ) by
        push_cast
        have : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast hpi.ne'
        field_simp
        rw [I_sq]; ring]
      rw [← ofReal_exp, Real.exp_log ht]
    have := hp ((-(Real.log t / (2 * Real.pi)) : ℝ) * I)
    rw [e] at this
    rw [← this, add_comm]
  have hbd : ∀ ε > 0, ∀ᶠ L : ℝ in atTop, ∀ t : ℝ, 0 < t → |Real.log t| = L →
      ‖p.eval (t : ℂ)‖ ≤ ε * t ^ k * Real.exp L := by
    intro ε hε
    obtain ⟨Y, hY⟩ := hline ε hε
    filter_upwards [eventually_ge_atTop (2 * Real.pi * Y)] with L hL t ht htL
    have ha : |(-(Real.log t / (2 * Real.pi)) : ℝ)| = L / (2 * Real.pi) := by
      rw [abs_neg, abs_div, htL, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
    have := hY (-(Real.log t / (2 * Real.pi))) (by
      rw [ha, le_div_iff₀' (by positivity)]; exact hL)
    rw [ha, mul_div_cancel₀ _ (by positivity)] at this
    rw [hval t ht, norm_mul, norm_pow, norm_real, Real.norm_eq_abs, abs_of_pos ht]
    calc _ ≤ t ^ k * (ε * Real.exp L) := by gcongr
      _ = _ := by ring
  have hlog : Tendsto (fun t : ℝ => -Real.log t) (𝓝[>] 0) atTop :=
    tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
  have hsmall : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t ∧ t < 1 := by
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Iio_mem_nhds (zero_lt_one (α := ℝ)))] with t h0 h1 using ⟨h0, h1⟩
  -- no coefficients below `k`
  have d1 : Polynomial.X ^ k ∣ p := by
    refine X_pow_dvd_of_littleO p k fun ε hε => ?_
    filter_upwards [hlog.eventually (hbd ε hε), hsmall] with t ht ⟨h0, h1⟩
    have := ht t h0 (abs_of_neg (Real.log_neg h0 h1))
    rw [Real.exp_neg, Real.exp_log h0] at this
    calc _ ≤ t * (ε * t ^ k * t⁻¹) := by gcongr
      _ = _ := by field_simp
  -- no coefficients above `k`, by reflecting
  have d2 : Polynomial.X ^ k ∣ p.reflect (2 * k) := by
    refine X_pow_dvd_of_littleO _ k fun ε hε => ?_
    filter_upwards [hlog.eventually (hbd ε hε), hsmall] with t ht ⟨h0, h1⟩
    have := ht t⁻¹ (by positivity) (by
      rw [Real.log_inv, abs_of_pos (by linarith [Real.log_neg h0 h1])])
    rw [Real.exp_neg, Real.exp_log h0] at this
    have e : (p.reflect (2 * k)).eval (t : ℂ) = (t : ℂ) ^ (2 * k) * p.eval ((t⁻¹ : ℝ) : ℂ) := by
      have ht0 : (t : ℂ) ≠ 0 := by exact_mod_cast h0.ne'
      have hs0 : ((t⁻¹ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (inv_pos.2 h0).ne'
      let _ := invertibleOfNonzero hs0
      have := Polynomial.eval₂_reflect_mul_pow (RingHom.id ℂ) ((t⁻¹ : ℝ) : ℂ) (2 * k) p hdeg
      simp only [invOf_eq_inv, Polynomial.eval₂_id] at this
      rw [← this]
      push_cast
      rw [inv_inv, inv_pow]
      field_simp
    rw [e, norm_mul, norm_pow, norm_real, Real.norm_eq_abs, abs_of_pos h0]
    calc _ ≤ t * (t ^ (2 * k) * (ε * t⁻¹ ^ k * t⁻¹)) := by gcongr
      _ = _ := by rw [two_mul, pow_add, inv_pow]; field_simp
  have hcoef : ∀ n, n ≠ k → p.coeff n = 0 := by
    intro n hn
    rcases lt_or_gt_of_ne hn with hlt | hgt
    · exact Polynomial.X_pow_dvd_iff.1 d1 n hlt
    · by_cases h2 : n ≤ 2 * k
      · have := Polynomial.X_pow_dvd_iff.1 d2 (2 * k - n) (by omega)
        rwa [Polynomial.coeff_reflect, Polynomial.revAt_le (by omega),
          show 2 * k - (2 * k - n) = n by omega] at this
      · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  have hpk : p = Polynomial.monomial k (p.coeff k) := by
    ext n
    by_cases hn : k = n
    · simp [hn]
    · simp [Polynomial.coeff_monomial, hn, hcoef n (Ne.symm hn)]
  have hc : ∀ z, P z = p.coeff k := by
    intro z
    have := hp (z - x₀)
    rw [hpk, Polynomial.eval_monomial, mul_comm] at this
    simp only [sub_add_cancel] at this
    exact mul_right_cancel₀ (pow_ne_zero _ (exp_ne_zero _)) this
  rw [hc z, hc w]

end UniqueRecurrences
