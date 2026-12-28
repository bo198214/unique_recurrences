/-
# A sickle where the criterion holds, and a second Abel function that is monotone on the arc

`F w = (w + τ) / (1 - τ w)` with `τ = tan (1/2)` has the fixed points `± i`, and the segment
`γ t = i t` is an initial curve. The Abel function `α = 2 arctan` satisfies the criterion. The Abel
function `β = α - i (exp (2π i α) - 1)` has `Im (β ∘ γ)` strictly increasing from `-∞` to `∞` and
`β 0 = α 0 = 0`, but `β ≠ α`. So monotonicity and unboundedness of the imaginary part along the
boundary arc (Criteria 2 and 3 of arXiv:1006.3981) do not imply uniqueness without a condition
inside the sickle.
-/
import UniqueRecurrences.Abel

open Complex Filter Topology Set

namespace UniqueRecurrences.Example

/-- `τ = tan (1/2)`. -/
noncomputable def τ : ℝ := Real.tan (1 / 2)

/-- The base function, a Möbius transformation with fixed points `± i`. -/
noncomputable def F (w : ℂ) : ℂ := (w + τ) / (1 - τ * w)

/-- The initial curve: the segment from `-i` to `i`. -/
noncomputable def γ (t : ℝ) : ℂ := t * I

/-- The inverse of `α`, equal to `tan (u / 2)`. -/
noncomputable def E (u : ℂ) : ℂ := I * (1 - exp (I * u)) / (1 + exp (I * u))

/-- The inside of the sickle. -/
noncomputable def C : Set ℂ := E '' {u | 0 < u.re ∧ u.re < 1}

/-- The regular Abel function, `2 arctan w`. -/
noncomputable def α (w : ℂ) : ℂ := -I * log ((1 + w * I) / (1 - w * I))

/-- The second Abel function. -/
noncomputable def β (w : ℂ) : ℂ := α w - I * (exp (2 * Real.pi * I * α w) - 1)

lemma exp_ne {u : ℂ} (h0 : -3 < u.re) (h1 : u.re < 3) : 1 + exp (I * u) ≠ 0 := by
  intro h
  have h2 : exp (I * u) = exp (Real.pi * I) := by rw [exp_pi_mul_I]; linear_combination h
  have h3 := congrArg (fun z => (log z).im) h2
  have p := Real.pi_gt_three
  rw [log_exp (by simp; linarith) (by simp; linarith), log_exp (by simp; linarith) (by simp)] at h3
  simp at h3
  linarith

lemma cayley_E {u : ℂ} (h0 : -3 < u.re) (h1 : u.re < 3) :
    (1 + E u * I) / (1 - E u * I) = exp (I * u) := by
  have h := exp_ne h0 h1
  have e1 : 1 + E u * I = 2 * exp (I * u) / (1 + exp (I * u)) := by
    rw [E]; field_simp; linear_combination (1 - exp (I * u)) * I_sq
  have e2 : 1 - E u * I = 2 / (1 + exp (I * u)) := by
    rw [E]; field_simp; linear_combination -(1 - exp (I * u)) * I_sq
  rw [e1, e2]; field_simp

lemma α_E {u : ℂ} (h0 : -3 < u.re) (h1 : u.re < 3) : α (E u) = u := by
  have p := Real.pi_gt_three
  rw [α, cayley_E h0 h1, log_exp (by simp; linarith) (by simp; linarith)]
  linear_combination -u * I_sq

lemma α_analytic {u : ℂ} (h0 : -3 < u.re) (h1 : u.re < 3) : AnalyticAt ℂ α (E u) := by
  have h := exp_ne h0 h1
  have p := Real.pi_gt_three
  have e2 : 1 - E u * I ≠ 0 := by
    have : 1 - E u * I = 2 / (1 + exp (I * u)) := by
      rw [E]; field_simp; linear_combination -(1 - exp (I * u)) * I_sq
    rw [this]; exact div_ne_zero two_ne_zero h
  have hs : (1 + E u * I) / (1 - E u * I) ∈ slitPlane := by
    rw [cayley_E h0 h1, mem_slitPlane_iff_arg]
    refine ⟨?_, exp_ne_zero _⟩
    rw [← log_im, log_exp (by simp; linarith) (by simp; linarith)]
    simp; linarith
  exact analyticAt_const.mul (AnalyticAt.clog (by fun_prop (disch := exact e2)) hs)

lemma E_deriv {u : ℂ} (h0 : -3 < u.re) (h1 : u.re < 3) :
    HasStrictDerivAt E (2 * exp (I * u) / (1 + exp (I * u)) ^ 2) u := by
  have h := exp_ne h0 h1
  have he : HasStrictDerivAt (fun u : ℂ => exp (I * u)) (exp (I * u) * (I * 1)) u :=
    ((hasStrictDerivAt_id u).const_mul I).cexp
  have := ((he.const_sub 1).const_mul I).div (he.const_add 1) h
  refine this.congr_deriv ?_
  linear_combination -(2 * exp (I * u) / (1 + exp (I * u)) ^ 2) * I_sq

lemma tau_eq : (τ : ℂ) = E 1 := by
  have h := exp_ne (u := 1) (by norm_num) (by norm_num)
  have h2 : exp (I * (1 / 2)) * exp (I * (1 / 2)) = exp (I * 1) := by
    rw [← exp_add]; ring_nf
  have h3 : exp (I * (1 / 2)) * exp (-(I * (1 / 2))) = 1 := by rw [← exp_add]; simp
  have hc : cos (1 / 2 : ℂ) ≠ 0 := by
    have : Real.cos (1 / 2) ≠ 0 :=
      (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩).ne'
    have h4 := ofReal_ne_zero.2 this
    push_cast at h4
    exact h4
  rw [τ, E]
  push_cast
  rw [tan_eq_sin_div_cos, div_eq_div_iff hc h, sin, cos, ← h2,
    show (1 / 2 : ℂ) * I = I * (1 / 2) by ring, show -(1 / 2 : ℂ) * I = -(I * (1 / 2)) by ring]
  linear_combination (I * exp (I * (1 / 2))) * h3

private lemma mobius_aux {a b : ℂ} (ha : 1 + a ≠ 0) (hb : 1 + b ≠ 0) (hc : 1 + a * b ≠ 0) :
    (I * (1 - a) / (1 + a) + I * (1 - b) / (1 + b)) /
      (1 - I * (1 - b) / (1 + b) * (I * (1 - a) / (1 + a))) = I * (1 - a * b) / (1 + a * b) := by
  have hd : 1 - I * (1 - b) / (1 + b) * (I * (1 - a) / (1 + a))
      = 2 * (1 + a * b) / ((1 + a) * (1 + b)) := by
    field_simp; linear_combination -(1 - b) * (1 - a) * I_sq
  have hn : I * (1 - a) / (1 + a) + I * (1 - b) / (1 + b)
      = 2 * I * (1 - a * b) / ((1 + a) * (1 + b)) := by
    field_simp; ring
  rw [hd, hn]; field_simp

lemma F_E {u : ℂ} (h0 : -2 < u.re) (h1 : u.re < 2) : F (E u) = E (u + 1) := by
  have a := exp_ne (u := u) (by linarith) (by linarith)
  have b := exp_ne (u := 1) (by norm_num) (by norm_num)
  have c := exp_ne (u := u + 1) (by simp; linarith) (by simp; linarith)
  have e : exp (I * (u + 1)) = exp (I * u) * exp (I * 1) := by rw [← exp_add]; ring_nf
  rw [e] at c
  rw [F, tau_eq, E, E, E, e]
  exact mobius_aux a b c

lemma γ_eq {t : ℝ} (ht : t ∈ J) : γ t = E (Real.log ((1 + t) / (1 - t)) * I) := by
  have h1 : 0 < 1 - t := by linarith [ht.2]
  have h2 : 0 < 1 + t := by linarith [ht.1]
  have e : exp (I * (Real.log ((1 + t) / (1 - t)) * I)) = (((1 - t) / (1 + t) : ℝ) : ℂ) := by
    rw [show I * ((Real.log ((1 + t) / (1 - t)) : ℝ) * I : ℂ)
      = ((-Real.log ((1 + t) / (1 - t)) : ℝ) : ℂ) by
        push_cast; linear_combination ((Real.log ((1 + t) / (1 - t)) : ℝ) : ℂ) * I_sq,
      ← ofReal_exp, ← Real.log_inv, Real.exp_log (by positivity), inv_div]
  have h2' : (1 + t : ℂ) ≠ 0 := by exact_mod_cast h2.ne'
  rw [E, e, γ]
  push_cast
  have : (1 : ℂ) + (1 - t) / (1 + t) = 2 / (1 + t) := by field_simp; ring
  rw [this]
  field_simp
  ring

/-- `α (i t) = i log ((1 + t) / (1 - t))`. -/
lemma α_γ {t : ℝ} (ht : t ∈ J) : α (γ t) = Real.log ((1 + t) / (1 - t)) * I := by
  rw [γ_eq ht, α_E (by simp) (by simp)]

lemma E_imag (u : ℂ) (hu : u.re = 0) : ∃ t ∈ J, γ t = E u := by
  set x := Real.exp (-u.im)
  have hx : 0 < x := Real.exp_pos _
  refine ⟨(1 - x) / (1 + x), ⟨?_, ?_⟩, ?_⟩
  · rw [lt_div_iff₀ (by positivity)]; linarith
  · rw [div_lt_iff₀ (by positivity)]; linarith
  · have : exp (I * u) = (x : ℂ) := by
      rw [ofReal_exp]; congr 1
      apply Complex.ext <;> simp [hu]
    rw [E, this, γ]; push_cast; ring

/-- The sickle is the image of the closed strip `0 ≤ Re u ≤ 1`. -/
lemma sickle_eq : sickle F γ C = E '' {u | 0 ≤ u.re ∧ u.re ≤ 1} := by
  ext w
  constructor
  · rintro ((⟨t, ht, rfl⟩ | ⟨u, hu, rfl⟩) | ⟨t, ht, rfl⟩)
    · exact ⟨_, by simp, (γ_eq ht).symm⟩
    · exact ⟨u, ⟨hu.1.le, hu.2.le⟩, rfl⟩
    · refine ⟨Real.log ((1 + t) / (1 - t)) * I + 1, by simp, ?_⟩
      rw [Function.comp_apply, γ_eq ht, F_E (by simp) (by simp)]
  · rintro ⟨u, ⟨h0, h1⟩, rfl⟩
    rcases h0.eq_or_lt with h0 | h0
    · obtain ⟨t, ht, h⟩ := E_imag u h0.symm
      exact Or.inl (Or.inl ⟨t, ht, h⟩)
    rcases h1.eq_or_lt with h1 | h1
    · obtain ⟨t, ht, h⟩ := E_imag (u - 1) (by simp [h1])
      refine Or.inr ⟨t, ht, ?_⟩
      rw [Function.comp_apply, h, F_E (by simp; linarith) (by simp; linarith), sub_add_cancel]
    · exact Or.inl (Or.inr ⟨u, ⟨h0, h1⟩, rfl⟩)

lemma E_map_nhds {u : ℂ} (h0 : -3 < u.re) (h1 : u.re < 3) : map E (𝓝 u) = 𝓝 (E u) :=
  (E_deriv h0 h1).map_nhds_eq (div_ne_zero (mul_ne_zero two_ne_zero (exp_ne_zero _))
    (pow_ne_zero 2 (exp_ne h0 h1)))

lemma C_isOpen : IsOpen C := by
  have ho : IsOpen {u : ℂ | 0 < u.re ∧ u.re < 1} := isOpen_Ioo.preimage continuous_re
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨u, hu, rfl⟩
  rw [← E_map_nhds (by linarith [hu.1]) (by linarith [hu.2])]
  exact image_mem_map (ho.mem_nhds hu)

lemma denom_ne (t : ℝ) : 1 - (τ : ℂ) * γ t ≠ 0 := fun h => by
  simpa [γ] using congrArg re h

lemma F_analytic (t : ℝ) : AnalyticAt ℂ F (γ t) := by
  have h := denom_ne t
  unfold F
  fun_prop (disch := exact h)

lemma F_deriv_ne (t : ℝ) : deriv F (γ t) ≠ 0 := by
  have h := denom_ne t
  have h1 := ((hasDerivAt_id (γ t)).add_const (τ : ℂ)).div
    (((hasDerivAt_id (γ t)).const_mul (τ : ℂ)).const_sub 1) h
  have h2 : deriv F (γ t) = _ := h1.deriv
  rw [h2]
  refine div_ne_zero (fun h3 => ?_) (pow_ne_zero 2 h)
  simp only [id] at h3
  have h4 : ((1 + τ ^ 2 : ℝ) : ℂ) = 0 := by push_cast; linear_combination h3
  have h5 : (1 + τ ^ 2 : ℝ) = 0 := by exact_mod_cast h4
  nlinarith [sq_nonneg τ]

lemma F_sides {t : ℝ} (ht : t ∈ J) :
    ∀ᶠ x in 𝓝 (γ t), x ∈ sickle F γ C ∨ F x ∈ sickle F γ C := by
  have hu0 : ((Real.log ((1 + t) / (1 - t)) : ℝ) * I : ℂ).re = 0 := by simp
  rw [γ_eq ht]
  generalize ((Real.log ((1 + t) / (1 - t)) : ℝ) * I : ℂ) = u at hu0 ⊢
  rw [← E_map_nhds (by rw [hu0]; norm_num) (by rw [hu0]; norm_num), eventually_map, sickle_eq]
  have ho : IsOpen {v : ℂ | -1 < v.re ∧ v.re < 1} := isOpen_Ioo.preimage continuous_re
  filter_upwards [ho.mem_nhds (show u ∈ _ from ⟨by rw [hu0]; norm_num, by rw [hu0]; norm_num⟩)]
    with v hv
  have h1 : -1 < v.re := hv.1
  have h2 : v.re < 1 := hv.2
  rcases le_or_gt 0 v.re with h | h
  · exact Or.inl ⟨v, ⟨h, h2.le⟩, rfl⟩
  · refine Or.inr ⟨v + 1, ⟨?_, ?_⟩, (F_E (by linarith) (by linarith)).symm⟩
    · rw [add_re, one_re]; linarith
    · rw [add_re, one_re]; linarith

/-- `F` and the segment `γ` form a sickle in the sense of `Sickle`. -/
theorem isSickle : Sickle F γ C where
  isOpen := C_isOpen
  cont := by unfold γ; fun_prop
  inj := fun s _ t _ h => by simpa [γ] using h
  analytic := fun t _ => F_analytic t
  deriv_ne := fun t _ => F_deriv_ne t
  sides := fun _ ht => F_sides ht

/-- The endpoints of `γ` are fixed points of `F`. -/
theorem fixed : F (γ 1) = γ 1 ∧ F (γ (-1)) = γ (-1) := by
  have h : 1 - (τ : ℂ) * I ≠ 0 := fun h => by simpa using congrArg re h
  have h' : 1 + (τ : ℂ) * I ≠ 0 := fun h => by simpa using congrArg re h
  constructor
  · simp only [F, γ, ofReal_one, one_mul]
    rw [div_eq_iff h]; linear_combination (τ : ℂ) * I_sq
  · simp only [F, γ, ofReal_neg, ofReal_one, neg_mul, one_mul, mul_neg, sub_neg_eq_add]
    rw [div_eq_iff h']; linear_combination (τ : ℂ) * I_sq

/-- `α` satisfies the criterion; in particular its hypotheses can be fulfilled. -/
theorem α_criterion : Criterion F (sickle F γ C) α where
  analytic := by
    rw [sickle_eq]; rintro _ ⟨u, hu, rfl⟩
    exact α_analytic (by linarith [hu.1]) (by linarith [hu.2])
  abel := by
    rw [sickle_eq]; rintro _ ⟨u, hu, rfl⟩ -
    rw [F_E (by linarith [hu.1]) (by linarith [hu.2]),
      α_E (u := u) (by linarith [hu.1]) (by linarith [hu.2]),
      α_E (u := u + 1) (by simp; linarith [hu.1]) (by simp; linarith [hu.2])]
  inj := by
    rw [sickle_eq]; rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ h
    rw [α_E (u := u) (by linarith [hu.1]) (by linarith [hu.2]),
      α_E (u := v) (by linarith [hv.1]) (by linarith [hv.2])] at h
    rw [h]
  cover := by
    intro w
    have h0 := Int.floor_le w.re
    have h1 := Int.lt_floor_add_one w.re
    have r : (w - (⌊w.re⌋ : ℤ)).re = w.re - ⌊w.re⌋ := by simp
    refine ⟨E (w - (⌊w.re⌋ : ℤ)), ?_, ⌊w.re⌋, ?_⟩
    · rw [sickle_eq]; exact ⟨_, ⟨by rw [r]; linarith, by rw [r]; linarith⟩, rfl⟩
    · rw [α_E (by rw [r]; linarith) (by rw [r]; linarith), sub_add_cancel]
  tile := by
    rw [sickle_eq]; rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ n hn h
    rw [α_E (u := u) (by linarith [hu.1]) (by linarith [hu.2]),
      α_E (u := v) (by linarith [hv.1]) (by linarith [hv.2])] at h
    have hr : v.re = u.re + n := by rw [h]; simp
    have hn' : (n : ℝ) ≤ 1 := by linarith [hu.1, hv.2]
    have hn1 : n = 1 := le_antisymm (by exact_mod_cast hn') hn
    refine ⟨hn1, ?_⟩
    rw [F_E (by linarith [hu.1]) (by linarith [hu.2]), h, hn1, Nat.cast_one]

/-- `β` is a holomorphic Abel function on the same sickle. -/
theorem β_isAbel : IsAbel F (sickle F γ C) β where
  analytic := fun z hz => by
    have h := α_criterion.analytic z hz
    unfold β; fun_prop
  abel := fun z hz hz' => by
    have : exp (2 * Real.pi * I * (α z + 1)) = exp (2 * Real.pi * I * α z) := by
      rw [mul_add, mul_one, exp_add, exp_two_pi_mul_I, mul_one]
    rw [β, β, α_criterion.abel z hz hz', this]; ring

/-- The real function `t ↦ log ((1 + t) / (1 - t))`, which is `Im α (γ t)`. -/
noncomputable def ℓ (t : ℝ) : ℝ := Real.log ((1 + t) / (1 - t))

lemma im_α_γ {t : ℝ} (ht : t ∈ J) : (α (γ t)).im = ℓ t := by rw [α_γ ht, ← ℓ]; simp

lemma im_β_γ {t : ℝ} (ht : t ∈ J) : (β (γ t)).im = ℓ t - Real.exp (-(2 * Real.pi * ℓ t)) + 1 := by
  have e : (2 * Real.pi * I * (ℓ t * I) : ℂ) = ((-(2 * Real.pi * ℓ t) : ℝ) : ℂ) := by
    push_cast; linear_combination (2 * Real.pi * ℓ t : ℂ) * I_sq
  rw [β, α_γ ht, ← ℓ, e, ← ofReal_exp]
  simp only [sub_im, mul_im, sub_re, I_re, I_im, ofReal_re, ofReal_im, one_re, one_im]
  ring

lemma ℓ_mono : StrictMonoOn ℓ J := by
  intro s hs t ht hst
  have h1 : 0 < 1 - s := by linarith [hs.2]
  have h2 : 0 < 1 - t := by linarith [ht.2]
  have h3 : 0 < 1 + s := by linarith [hs.1]
  refine Real.log_lt_log (by positivity) ?_
  rw [div_lt_div_iff₀ h1 h2]; nlinarith

lemma ℓ_top : Tendsto ℓ (𝓝[<] 1) atTop := by
  refine Real.tendsto_log_atTop.comp (Tendsto.pos_mul_atTop (C := 2) two_pos ?_ ?_)
  · have : Tendsto (fun t : ℝ => 1 + t) (𝓝 1) (𝓝 (1 + 1)) := by
      exact (continuous_const.add continuous_id).tendsto 1
    norm_num at this
    exact this.mono_left nhdsWithin_le_nhds
  · refine tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
    · have : Tendsto (fun t : ℝ => 1 - t) (𝓝 1) (𝓝 (1 - 1)) :=
        (continuous_const.sub continuous_id).tendsto 1
      rw [sub_self] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact sub_pos.2 (show t < 1 from ht)

lemma ℓ_neg (t : ℝ) : ℓ (-t) = -ℓ t := by
  rw [ℓ, ℓ, ← Real.log_inv, inv_div, sub_neg_eq_add, ← sub_eq_add_neg]

lemma ℓ_bot : Tendsto ℓ (𝓝[>] (-1)) atBot := by
  have h : Tendsto (fun t : ℝ => -t) (𝓝[>] (-1)) (𝓝[<] 1) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Tendsto (fun t : ℝ => -t) (𝓝 (-1)) (𝓝 (- -1)) := continuous_neg.tendsto _
      rw [neg_neg] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      have : (-1 : ℝ) < t := ht
      show -t < 1
      linarith
  have := tendsto_neg_atTop_atBot.comp (ℓ_top.comp h)
  refine this.congr fun t => ?_
  simp [ℓ_neg]

private lemma mono_aux : StrictMono fun s : ℝ => s - Real.exp (-(2 * Real.pi * s)) + 1 := by
  intro s t h
  have : Real.exp (-(2 * Real.pi * t)) < Real.exp (-(2 * Real.pi * s)) :=
    Real.exp_lt_exp.2 (by nlinarith [Real.pi_pos])
  simp only; linarith

/-- **Criteria 2 and 3 do not give uniqueness as they stand.** On the sickle of `F` and `γ` both
`α` and `β` are holomorphic Abel functions with value `0` at `0 = γ 0`; along `γ` the imaginary
part of each is strictly increasing from `-∞` to `∞`; and `α ≠ β`. -/
theorem monotone_im_not_unique :
    IsAbel F (sickle F γ C) α ∧ IsAbel F (sickle F γ C) β ∧ α (γ 0) = 0 ∧ β (γ 0) = 0 ∧
    StrictMonoOn (fun t => (α (γ t)).im) J ∧ StrictMonoOn (fun t => (β (γ t)).im) J ∧
    Tendsto (fun t => (α (γ t)).im) (𝓝[<] 1) atTop ∧
    Tendsto (fun t => (α (γ t)).im) (𝓝[>] (-1)) atBot ∧
    Tendsto (fun t => (β (γ t)).im) (𝓝[<] 1) atTop ∧
    Tendsto (fun t => (β (γ t)).im) (𝓝[>] (-1)) atBot ∧
    ¬ EqOn α β (sickle F γ C) := by
  have hJ1 : ∀ᶠ t in 𝓝[<] (1 : ℝ), t ∈ J := Ioo_mem_nhdsLT (by norm_num)
  have hJ2 : ∀ᶠ t in 𝓝[>] (-1 : ℝ), t ∈ J := Ioo_mem_nhdsGT (by norm_num)
  have z : (0 : ℝ) ∈ J := by constructor <;> norm_num
  have a0 : α (γ 0) = 0 := by rw [α_γ z]; simp
  refine ⟨α_criterion.toIsAbel, β_isAbel, a0, by rw [β, a0]; simp, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro s hs t ht h
    simp only [im_α_γ hs, im_α_γ ht]; exact ℓ_mono hs ht h
  · intro s hs t ht h
    simp only [im_β_γ hs, im_β_γ ht]; exact mono_aux (ℓ_mono hs ht h)
  · exact ℓ_top.congr' (by filter_upwards [hJ1] with t ht using (im_α_γ ht).symm)
  · exact ℓ_bot.congr' (by filter_upwards [hJ2] with t ht using (im_α_γ ht).symm)
  · refine tendsto_atTop_mono' _ ?_ ℓ_top
    filter_upwards [hJ1, ℓ_top.eventually_ge_atTop 0] with t ht h
    rw [im_β_γ ht]
    have : Real.exp (-(2 * Real.pi * ℓ t)) ≤ 1 :=
      Real.exp_le_one_iff.2 (by have := mul_nonneg Real.pi_pos.le h; linarith)
    linarith
  · refine tendsto_atBot_mono' _ ?_ (tendsto_atBot_add_const_right _ 1 ℓ_bot)
    filter_upwards [hJ2] with t ht
    rw [im_β_γ ht]
    linarith [Real.exp_pos (-(2 * Real.pi * ℓ t))]
  · intro h
    have h1 := h (Sickle.left_mem (F := F) (γ := γ) (C := C) (t := 1 / 2)
      (by constructor <;> norm_num))
    have hh : (1 / 2 : ℝ) ∈ J := by constructor <;> norm_num
    have h2 := congrArg im h1
    rw [im_α_γ hh, im_β_γ hh] at h2
    have h3 : Real.exp (-(2 * Real.pi * ℓ (1 / 2))) < 1 := by
      refine (Real.exp_lt_exp.2 (?_ : _ < (0 : ℝ))).trans_eq Real.exp_zero
      have : 0 < ℓ (1 / 2) := Real.log_pos (by norm_num)
      have := mul_pos Real.pi_pos this
      linarith
    linarith

end UniqueRecurrences.Example
