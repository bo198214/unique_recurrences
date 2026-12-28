/-
# Uniqueness of the Gamma function

`GammaSol F`: `F` is holomorphic on `Re z > 0`, `F (z+1) = z F z` and `F 1 = 1`. We prove that each of
the following conditions forces `F = Γ`:

* `GammaSol.eq_Gamma_of_line`: some exponential bound on `1 ≤ Re z < 2`, together with the sharp bound
  `F (1+iy) = o(√|y| exp (3π/2 |y|))` on one line;
* `GammaSol.eq_Gamma_of_weighted`: `F z = o(|Im z|^(Re z - 1/2) exp (3π/2 |Im z|))` on the strip;
* `GammaSol.eq_Gamma_of_strip`: `F z = o(exp (3π/2 |Im z|))` on the strip;
* `GammaSol.eq_Gamma_of_bounded`: `F` is bounded on the strip (Wielandt's theorem);
* `GammaSol.eq_Gamma_of_zeroFree`: some exponential bound on the strip, `F` has no zeros, and `F` is
  real on the positive half-line;
* `GammaSol.eq_Gamma_of_logConvex`: `F` is positive and log-convex on the positive half-line
  (Bohr-Mollerup).

`gammaWitness` shows that `o` cannot be replaced by `O` in the first three.
-/
import UniqueRecurrences.PeriodicLine
import UniqueRecurrences.GammaBounds

open Complex Filter Topology Set

namespace UniqueRecurrences

/-- Normalised holomorphic solutions of `F (z+1) = z F z` on the right half-plane. -/
structure GammaSol (F : ℂ → ℂ) : Prop where
  diff : DifferentiableOn ℂ F {z | 0 < z.re}
  rec' : ∀ z : ℂ, 0 < z.re → F (z + 1) = z * F z
  one : F 1 = 1

theorem gammaSol_Gamma : GammaSol Gamma where
  diff := fun z hz => (differentiableAt_Gamma z fun m h => by
    have hz : 0 < z.re := hz
    have : (0 : ℝ) ≤ m := m.cast_nonneg
    simp [h] at hz
    linarith).differentiableWithinAt
  rec' := fun z hz => Gamma_add_one z (by rintro rfl; simp at hz)
  one := Gamma_one

namespace GammaSol

variable {F : ℂ → ℂ}

/-- Every solution is `Γ` times an entire 1-periodic function. -/
theorem exists_periodic (hF : GammaSol F) :
    ∃ P : ℂ → ℂ, Differentiable ℂ P ∧ (∀ z, P (z + 1) = P z) ∧
      ∀ z : ℂ, 0 < z.re → F z = P z * Gamma z := by
  set h : ℂ → ℂ := fun z => F z * (Gamma z)⁻¹ with hh
  have h1 : ∀ z : ℂ, 0 < z.re → h (z + 1) = h z := by
    intro z hz
    have hz0 : z ≠ 0 := by rintro rfl; simp at hz
    simp only [hh, hF.rec' z hz, Gamma_add_one z hz0]
    have := Gamma_ne_zero_of_re_pos hz
    field_simp
  have hn : ∀ (n : ℕ) (z : ℂ), 0 < z.re → h (z + n) = h z := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      intro z hz
      rw [Nat.cast_succ, ← add_assoc, h1 _ (by simp; positivity), ih z hz]
  have hd : DifferentiableOn ℂ h {z | 0 < z.re} :=
    hF.diff.mul differentiable_one_div_Gamma.differentiableOn
  have hopen : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const continuous_re
  set N : ℂ → ℕ := fun z => ⌈-z.re⌉₊ + 1 with hN
  have hNp : ∀ z : ℂ, 0 < (z + N z).re := by
    intro z
    have := Nat.le_ceil (-z.re)
    simp [hN]
    linarith
  have key : ∀ (z : ℂ) (n : ℕ), 0 < (z + n).re → h (z + N z) = h (z + n) := by
    intro z n hz
    rw [← hn n _ (hNp z), ← hn (N z) _ hz]
    congr 1; ring
  refine ⟨fun z => h (z + N z), fun z => ?_, fun z => ?_, fun z hz => ?_⟩
  · have hev : ∀ᶠ w in 𝓝 z, h (w + N w) = h (w + N z) := by
      have : IsOpen {w : ℂ | 0 < (w + N z).re} :=
        isOpen_lt continuous_const (by fun_prop)
      filter_upwards [this.mem_nhds (hNp z)] with w hw using key w _ hw
    refine DifferentiableAt.congr_of_eventuallyEq ?_ hev
    have hmem : z + N z ∈ {z : ℂ | 0 < z.re} := hNp z
    have := (hd _ hmem).differentiableAt (hopen.mem_nhds hmem)
    exact DifferentiableAt.comp (g := h) (f := fun w : ℂ => w + (N z : ℂ)) z this
      (differentiableAt_id.add_const _)
  · have h2 : 0 < (z + (1 + N (z + 1) : ℕ)).re := by
      have := hNp (z + 1)
      push_cast
      rwa [← add_assoc]
    show h (z + 1 + N (z + 1)) = h (z + N z)
    rw [key z _ h2]
    push_cast
    rw [add_assoc]
  · show F z = h (z + N z) * Gamma z
    rw [hn _ z hz, hh]
    have := Gamma_ne_zero_of_re_pos hz
    field_simp

/-- An exponential bound for `F` on the strip gives one for the periodic factor. -/
theorem periodic_bound {P : ℂ → ℂ} (hP : ∀ z : ℂ, 0 < z.re → F z = P z * Gamma z)
    {c C : ℝ} (h : ∀ z : ℂ, 1 ≤ z.re → z.re < 2 → ‖F z‖ ≤ C * Real.exp (c * |z.im|)) :
    ∃ C', ∀ z : ℂ, 1 ≤ z.re → z.re < 1 + 1 →
      ‖P z‖ ≤ C' * Real.exp ((c + Real.pi) * |z.im|) := by
  obtain ⟨B, hB0, hB⟩ := exists_norm_inv_Gamma_le
  refine ⟨C * B, fun z h1 h2 => ?_⟩
  have h2 : z.re < 2 := by linarith
  have hG := Gamma_ne_zero_of_re_pos (s := z) (by linarith)
  have e : P z = F z * (Gamma z)⁻¹ := by
    rw [hP z (by linarith)]; field_simp
  rw [e, norm_mul]
  calc _ ≤ (C * Real.exp (c * |z.im|)) * (B * Real.exp (Real.pi * |z.im|)) :=
        mul_le_mul (h z h1 h2) (hB z h1 h2.le) (norm_nonneg _) ((norm_nonneg _).trans (h z h1 h2))
    _ = _ := by rw [add_mul, Real.exp_add]; ring

/-- If the periodic factor is constant, then `F = Γ`. -/
theorem eq_Gamma_of_const (hF : GammaSol F) {P : ℂ → ℂ}
    (hP : ∀ z : ℂ, 0 < z.re → F z = P z * Gamma z) (hc : ∀ z w, P z = P w) {z : ℂ}
    (hz : 0 < z.re) : F z = Gamma z := by
  have h1 := hP 1 (by simp)
  rw [hF.one, Gamma_one, mul_one] at h1
  rw [hP z hz, hc z 1, ← h1, one_mul]

/-- **Main theorem.** Let `F` satisfy *some* exponential bound on `1 ≤ Re z < 2`, and
`F (1+iy) = o(√|y| exp (3π/2 |y|))` on the line `Re z = 1`. Then `F = Γ`. -/
theorem eq_Gamma_of_line (hF : GammaSol F) {c C : ℝ}
    (hstrip : ∀ z : ℂ, 1 ≤ z.re → z.re < 2 → ‖F z‖ ≤ C * Real.exp (c * |z.im|))
    (hline : ∀ ε > 0, ∃ Y : ℝ, ∀ y : ℝ, Y ≤ |y| →
      ‖F (1 + y * I)‖ ≤ ε * (√|y| * Real.exp (3 * Real.pi / 2 * |y|)))
    {z : ℂ} (hz : 0 < z.re) : F z = Gamma z := by
  obtain ⟨P, hPd, hPp, hP⟩ := hF.exists_periodic
  obtain ⟨C', hC'⟩ := periodic_bound hP hstrip
  refine hF.eq_Gamma_of_const hP (periodic_eq_const_of_line hPd hPp hC' 1 fun ε hε => ?_) hz
  obtain ⟨Y, hY⟩ := hline ε hε
  refine ⟨Y, fun y hy => ?_⟩
  have hG : 0 < ‖Gamma (1 + y * I)‖ :=
    norm_pos_iff.2 (Gamma_ne_zero_of_re_pos (by simp))
  have h1 := hY y hy
  rw [hP _ (by simp), norm_mul] at h1
  have h2 := sqrt_le_norm_Gamma_line y
  have h3 : ‖P (1 + y * I)‖ * ‖Gamma (1 + y * I)‖
      ≤ ε * Real.exp (2 * Real.pi * |y|) * ‖Gamma (1 + y * I)‖ := by
    calc _ ≤ _ := h1
      _ ≤ ε * (Real.exp (Real.pi / 2 * |y|) * ‖Gamma (1 + y * I)‖
            * Real.exp (3 * Real.pi / 2 * |y|)) := by gcongr
      _ = ε * (Real.exp (Real.pi / 2 * |y|) * Real.exp (3 * Real.pi / 2 * |y|))
            * ‖Gamma (1 + y * I)‖ := by ring
      _ = _ := by rw [← Real.exp_add]; ring_nf
  rw [ofReal_one]
  exact le_of_mul_le_mul_right h3 hG

/-- Uniqueness under `F z = o(|Im z|^(Re z - 1/2) exp (3π/2 |Im z|))` on `1 ≤ Re z < 2`. -/
theorem eq_Gamma_of_weighted (hF : GammaSol F)
    (h : ∀ ε > 0, ∃ Y : ℝ, ∀ z : ℂ, 1 ≤ z.re → z.re < 2 → Y ≤ |z.im| →
      ‖F z‖ ≤ ε * (|z.im| ^ (z.re - 1 / 2) * Real.exp (3 * Real.pi / 2 * |z.im|)))
    {z : ℂ} (hz : 0 < z.re) : F z = Gamma z := by
  obtain ⟨Y, hY⟩ := h 1 one_pos
  have hpi := Real.pi_pos
  -- on the compact part, `F` is bounded by continuity
  have hK : IsCompact (Icc (1 : ℝ) 2 ×ℂ Icc (-(max Y 1)) (max Y 1)) :=
    isCompact_Icc.reProdIm isCompact_Icc
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn
    (hF.diff.continuousOn.mono fun w hw => by
      have : (1 : ℝ) ≤ w.re := hw.1.1
      show 0 < w.re
      linarith)
  refine hF.eq_Gamma_of_line (c := 3 * Real.pi / 2 + 2) (C := max B 1) (fun w h1 h2 => ?_)
    (fun ε hε => ?_) hz
  · by_cases hy : |w.im| ≤ max Y 1
    · calc _ ≤ B := hB w ⟨⟨h1, h2.le⟩, abs_le.1 hy⟩
        _ ≤ max B 1 := le_max_left _ _
        _ ≤ _ := le_mul_of_one_le_right (by positivity) (Real.one_le_exp (by positivity))
    · push Not at hy
      have hy1 : 1 ≤ |w.im| := (le_max_right _ _).trans hy.le
      have hp : |w.im| ^ (w.re - 1 / 2) ≤ Real.exp (2 * |w.im|) := by
        calc _ ≤ |w.im| ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hy1 (by linarith)
          _ ≤ Real.exp |w.im| ^ (2 : ℝ) := by
            gcongr
            linarith [Real.add_one_le_exp |w.im|]
          _ = _ := by rw [← Real.exp_mul, mul_comm]
      calc _ ≤ _ := hY w h1 h2 ((le_max_left _ _).trans hy.le)
        _ ≤ max B 1 * (Real.exp (2 * |w.im|) * Real.exp (3 * Real.pi / 2 * |w.im|)) := by
          gcongr
          exact le_max_right _ _
        _ = _ := by rw [← Real.exp_add]; ring_nf
  · obtain ⟨Y', hY'⟩ := h ε hε
    refine ⟨Y', fun y hy => ?_⟩
    have := hY' (1 + y * I) (by simp) (by simp) (by simpa using hy)
    rw [Real.sqrt_eq_rpow]
    convert this using 4 <;> norm_num

/-- Uniqueness under `F z = o(exp (3π/2 |Im z|))` on `1 ≤ Re z < 2`. -/
theorem eq_Gamma_of_strip (hF : GammaSol F) (h : StripLittleO 1 (3 * Real.pi / 2) F)
    {z : ℂ} (hz : 0 < z.re) : F z = Gamma z := by
  refine hF.eq_Gamma_of_weighted (fun ε hε => ?_) hz
  obtain ⟨Y, hY⟩ := h ε hε
  refine ⟨max Y 1, fun w h1 h2 hy => (hY w h1 (by linarith) ((le_max_left _ _).trans hy)).trans ?_⟩
  have : 1 ≤ |w.im| ^ (w.re - 1 / 2) :=
    Real.one_le_rpow ((le_max_right _ _).trans hy) (by linarith)
  gcongr
  exact le_mul_of_one_le_left (Real.exp_pos _).le this

/-- **Wielandt's theorem.** A solution that is bounded on `1 ≤ Re z < 2` is the Gamma function. -/
theorem eq_Gamma_of_bounded (hF : GammaSol F) {C : ℝ}
    (h : ∀ z : ℂ, 1 ≤ z.re → z.re < 2 → ‖F z‖ ≤ C) {z : ℂ} (hz : 0 < z.re) : F z = Gamma z :=
  hF.eq_Gamma_of_strip
    (.of_bounded (by positivity) fun w h1 h2 => h w h1 (by linarith)) hz

/-- **Zero-free criterion.** A solution with *some* exponential bound on the strip, without zeros and
real on the positive half-line, is the Gamma function. -/
theorem eq_Gamma_of_zeroFree (hF : GammaSol F) {c C : ℝ}
    (hstrip : ∀ z : ℂ, 1 ≤ z.re → z.re < 2 → ‖F z‖ ≤ C * Real.exp (c * |z.im|))
    (hzero : ∀ z : ℂ, 0 < z.re → F z ≠ 0) (hreal : ∀ x : ℝ, 0 < x → (F x).im = 0)
    {z : ℂ} (hz : 0 < z.re) : F z = Gamma z := by
  obtain ⟨P, hPd, hPp, hP⟩ := hF.exists_periodic
  obtain ⟨C', hC'⟩ := periodic_bound hP hstrip
  obtain ⟨k, p, -, hp⟩ := periodic_eq_laurent hPd hPp hC'
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hP0 : ∀ w, P w ≠ 0 := by
    intro w h0
    obtain ⟨n, h1, -, -⟩ := exists_int_mem_strip 1 w
    have h2 : P (w - n) = 0 := by
      rw [← h0]; simpa using Function.Periodic.sub_int_mul_eq (f := P) (c := 1) hPp n
    exact hzero (w - n) (by linarith) (by rw [hP _ (by linarith), h2, zero_mul])
  have hroot : ∀ q : ℂ, q ≠ 0 → p.eval q ≠ 0 := by
    intro q hq
    have e : exp (2 * Real.pi * I * (log q / (2 * Real.pi * I))) = q := by
      rw [mul_div_cancel₀ _ (by simp [hpi]), exp_log hq]
    rw [← e, ← hp]
    exact mul_ne_zero (pow_ne_zero _ (exp_ne_zero _)) (hP0 _)
  have hpne : p ≠ 0 := by
    rintro rfl; exact hroot 1 one_ne_zero (by simp)
  -- `p` is a monomial
  obtain ⟨j, a, hpj⟩ : ∃ (j : ℕ) (a : ℂ), p = Polynomial.X ^ j * Polynomial.C a := by
    obtain ⟨r, hr, hnd⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd p hpne 0
    rw [Polynomial.C_0, sub_zero] at hr hnd
    have hdeg0 : r.degree = 0 := by
      by_contra hdeg
      obtain ⟨q, hq⟩ := Complex.exists_root (f := r) (by
        rw [← not_le]
        intro hle
        have hC := Polynomial.eq_C_of_degree_le_zero hle
        refine hdeg (hC ▸ Polynomial.degree_C fun h0 => ?_)
        rw [h0, Polynomial.C_0] at hC
        exact hnd (hC ▸ dvd_zero _))
      by_cases hq0 : q = 0
      · subst hq0
        exact hnd (Polynomial.X_dvd_iff.2 (by rwa [Polynomial.coeff_zero_eq_eval_zero]))
      · refine hroot q hq0 ?_
        rw [hr, Polynomial.eval_mul, hq.eq_zero, mul_zero]
    refine ⟨Polynomial.rootMultiplicity 0 p, r.coeff 0, ?_⟩
    rw [← Polynomial.eq_C_of_degree_eq_zero hdeg0]
    exact hr
  have hP1 : P 1 = 1 := by
    have := hP 1 (by simp)
    rwa [hF.one, Gamma_one, mul_one, eq_comm] at this
  have ha : a = 1 := by
    have := hp 1
    rw [hpj, hP1, mul_one, mul_one, exp_two_pi_mul_I] at this
    simpa using this.symm
  have hq : ∀ w, exp (2 * Real.pi * I * w) ^ k * P w = exp (2 * Real.pi * I * w) ^ j := by
    intro w; rw [hp, hpj, ha]; simp
  have hPreal : ∀ x : ℝ, 0 < x → (P x).im = 0 := by
    intro x hx
    have h1 := hreal x hx
    rw [hP x (by simpa using hx), Gamma_ofReal, im_mul_ofReal] at h1
    exact (mul_eq_zero.1 h1).resolve_right (Real.Gamma_pos_of_pos hx).ne'
  -- at `x = 1 + 1/(4d)` the `d`-th power of `exp (2π i x)` is `i`
  have hI : ∀ d : ℕ, d ≠ 0 →
      exp (2 * Real.pi * I * ((1 + 1 / (4 * d) : ℝ) : ℂ)) ^ d = I := by
    intro d hd
    have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast hd
    rw [← exp_natCast_mul, show (d : ℂ) * (2 * Real.pi * I * ((1 + 1 / (4 * d) : ℝ) : ℂ))
        = d * (2 * Real.pi * I) + Real.pi / 2 * I by push_cast; field_simp; ring,
      exp_add, exp_nat_mul_two_pi_mul_I, one_mul, exp_pi_div_two_mul_I]
  have hjk : j = k := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hlt
      have h1 := hq ((1 + 1 / (4 * (d + 1 : ℕ)) : ℝ) : ℂ)
      have h2 := hPreal (1 + 1 / (4 * (d + 1 : ℕ))) (by positivity)
      rw [add_assoc, pow_add, hI (d + 1) (by omega), mul_assoc] at h1
      have h3 := mul_left_cancel₀ (pow_ne_zero j (exp_ne_zero _)) (h1.trans (mul_one _).symm)
      have h4 := congrArg re h3
      rw [I_mul_re, h2] at h4
      simp at h4
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hgt
      have h1 := hq ((1 + 1 / (4 * (d + 1 : ℕ)) : ℝ) : ℂ)
      have h2 := hPreal (1 + 1 / (4 * (d + 1 : ℕ))) (by positivity)
      rw [add_assoc, pow_add, hI (d + 1) (by omega)] at h1
      have h3 := mul_left_cancel₀ (pow_ne_zero k (exp_ne_zero _)) h1
      rw [h3] at h2
      simp at h2
  have hone : ∀ w, P w = 1 := by
    intro w
    have := hq w
    rw [hjk] at this
    exact mul_left_cancel₀ (pow_ne_zero k (exp_ne_zero _)) (this.trans (mul_one _).symm)
  rw [hP z hz, hone, one_mul]

/-- **Bohr-Mollerup for holomorphic solutions.** Combines Mathlib's real theorem with the identity
theorem. No growth condition is needed. -/
theorem eq_Gamma_of_logConvex (hF : GammaSol F) (hreal : ∀ x : ℝ, 0 < x → (F x).im = 0)
    (hpos : ∀ x : ℝ, 0 < x → 0 < (F x).re)
    (hconv : ConvexOn ℝ (Ioi 0) (fun x : ℝ => Real.log (F x).re))
    {z : ℂ} (hz : 0 < z.re) : F z = Gamma z := by
  have hR : EqOn (fun x : ℝ => (F x).re) Real.Gamma (Ioi 0) := by
    refine Real.eq_Gamma_of_log_convex hconv (fun {y} hy => ?_) (fun {y} hy => hpos y hy) ?_
    · have := hF.rec' y (by simpa using hy)
      push_cast
      rw [this, re_ofReal_mul]
    · simp [hF.one]
  have hx : ∀ x : ℝ, 0 < x → F x = Gamma x := by
    intro x hx
    rw [Gamma_ofReal, ← hR hx]
    exact Complex.ext (by simp) (by simp [hreal x hx])
  have hopen : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const continuous_re
  have hconvU : IsPreconnected {z : ℂ | 0 < z.re} := (convex_halfSpace_re_gt 0).isPreconnected
  refine (hF.diff.analyticOnNhd hopen).eqOn_of_preconnected_of_frequently_eq
    (gammaSol_Gamma.diff.analyticOnNhd hopen) hconvU (z₀ := 1) (by simp) ?_ hz
  have ht : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[≠] 1) (𝓝[≠] 1) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · simpa using (continuous_ofReal.tendsto 1).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with x hx
      have hx : x ≠ 1 := hx
      simpa using hx
  refine ht.frequently (Eventually.frequently ?_)
  filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds (zero_lt_one (α := ℝ)))] with x h0 using hx x h0

end GammaSol

/-! ### Sharpness -/

/-- The solutions `Γ(z) (1 + c sin (2πz))`. -/
noncomputable def gammaWitness (c : ℝ) (z : ℂ) : ℂ := Gamma z * (1 + c * sin (2 * Real.pi * z))

theorem gammaWitness_sol (c : ℝ) : GammaSol (gammaWitness c) where
  diff := gammaSol_Gamma.diff.mul (by fun_prop)
  rec' := fun z hz => by
    simp only [gammaWitness, gammaSol_Gamma.rec' z hz, mul_add, mul_one, sin_add_two_pi]
    ring
  one := by simp [gammaWitness, sin_two_pi]

theorem gammaWitness_real (c x : ℝ) : (gammaWitness c x).im = 0 := by
  have : gammaWitness c x = ((Real.Gamma x * (1 + c * Real.sin (2 * Real.pi * x)) : ℝ) : ℂ) := by
    simp [gammaWitness, Gamma_ofReal]
  rw [this, ofReal_im]

theorem gammaWitness_ne {c : ℝ} (hc : c ≠ 0) : gammaWitness c (5 / 4) ≠ Gamma (5 / 4) := by
  have hs : sin (2 * Real.pi * (5 / 4)) = 1 := by
    rw [show (2 * Real.pi * (5 / 4) : ℂ) = Real.pi / 2 + 2 * Real.pi by ring, sin_add_two_pi,
      sin_pi_div_two]
  have hG : Gamma (5 / 4) ≠ 0 := Gamma_ne_zero_of_re_pos (by norm_num)
  rw [gammaWitness, hs]
  intro h
  have : (c : ℂ) = 0 := by
    have h2 : Gamma (5 / 4) * (c : ℂ) = 0 := by linear_combination h
    exact (mul_eq_zero.1 h2).resolve_left hG
  exact hc (by exact_mod_cast this)

lemma norm_witness_factor_le (c : ℝ) (z : ℂ) :
    ‖(1 + c * sin (2 * Real.pi * z) : ℂ)‖ ≤ (1 + |c|) * Real.exp (2 * Real.pi * |z.im|) := by
  have hpi := Real.pi_pos
  have h1 : ‖sin (2 * Real.pi * z)‖ ≤ Real.exp (2 * Real.pi * |z.im|) := by
    have := norm_sin_le (2 * Real.pi * z)
    have e : (2 * Real.pi * z : ℂ).im = 2 * Real.pi * z.im := by simp
    rwa [e, abs_mul, abs_of_pos (by positivity)] at this
  have h2 : 1 ≤ Real.exp (2 * Real.pi * |z.im|) := Real.one_le_exp (by positivity)
  calc _ ≤ ‖(1 : ℂ)‖ + ‖(c * sin (2 * Real.pi * z) : ℂ)‖ := norm_add_le _ _
    _ ≤ 1 + |c| * Real.exp (2 * Real.pi * |z.im|) := by
      rw [norm_one, norm_mul, norm_real, Real.norm_eq_abs]; gcongr
    _ ≤ _ := by nlinarith [abs_nonneg c]

/-- The witnesses satisfy an exponential bound on the strip. -/
theorem gammaWitness_strip (c : ℝ) : ∃ C : ℝ, ∀ z : ℂ, 1 ≤ z.re → z.re < 2 →
    ‖gammaWitness c z‖ ≤ C * Real.exp (2 * Real.pi * |z.im|) := by
  obtain ⟨M, hM0, hM⟩ := exists_norm_Gamma_le
  refine ⟨M * (1 + |c|), fun z h1 h2 => ?_⟩
  rw [gammaWitness, norm_mul]
  calc _ ≤ M * ((1 + |c|) * Real.exp (2 * Real.pi * |z.im|)) :=
        mul_le_mul (hM z h1 h2.le) (norm_witness_factor_le c z) (norm_nonneg _) hM0.le
    _ = _ := by ring

/-- **Sharpness.** On the line `Re z = 1` the witnesses are `O(√|y| exp (3π/2 |y|))`, so `o` cannot be
replaced by `O` in `GammaSol.eq_Gamma_of_line`. -/
theorem gammaWitness_line (c : ℝ) {y : ℝ} (hy : 1 ≤ |y|) :
    ‖gammaWitness c (1 + y * I)‖
      ≤ 4 * (1 + |c|) * (√|y| * Real.exp (3 * Real.pi / 2 * |y|)) := by
  have h2 := norm_witness_factor_le c (1 + y * I)
  rw [show (1 + y * I : ℂ).im = y by simp] at h2
  rw [gammaWitness, norm_mul]
  calc _ ≤ (4 * √|y| * Real.exp (-(Real.pi / 2 * |y|)))
        * ((1 + |c|) * Real.exp (2 * Real.pi * |y|)) :=
        mul_le_mul (norm_Gamma_line_le hy) h2 (norm_nonneg _) (by positivity)
    _ = 4 * (1 + |c|) * (√|y| * (Real.exp (-(Real.pi / 2 * |y|)) * Real.exp (2 * Real.pi * |y|))) := by
        ring
    _ = _ := by rw [← Real.exp_add]; ring_nf

end UniqueRecurrences
