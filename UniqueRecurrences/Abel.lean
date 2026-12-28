/-
# Uniqueness of Abel functions on a sickle between two fixed points

Formalisation of the uniqueness criterion of H. Trappmann and D. Kouznetsov, *Uniqueness of
holomorphic Abel functions at a complex fixed point pair* (arXiv:1006.3981), Theorems 1 and 2, and
of a version in which the second Abel function is only required to stay within bounded distance of
the first one on the sickle.

What is a hypothesis here and not derived:
* `Sickle.sides` (near a point of the left boundary arc `γ`, each point lies in the sickle or is
  mapped into it by `F`) and `Sickle.deriv_ne`;
* `Criterion.tile` (integer translates of `α(H)` meet only along the image of the boundary arc).
  The article uses it when it passes from the Abel equation to `q (z + 1) = q z + 1`.
-/
import UniqueRecurrences.Periodic

open Complex Filter Topology Set

namespace UniqueRecurrences

/-! ### Two facts on holomorphic functions -/

/-- A holomorphic function which is injective near `z₀` has nonzero derivative at `z₀`. -/
theorem deriv_ne_zero_of_injOn_nhds {f : ℂ → ℂ} {z₀ : ℂ} (hf : AnalyticAt ℂ f z₀)
    {N : Set ℂ} (hN : N ∈ 𝓝 z₀) (hinj : InjOn f N) : deriv f z₀ ≠ 0 := by
  intro hd
  have hf' : AnalyticAt ℂ (fun z => f z - f z₀) z₀ := hf.sub analyticAt_const
  have hne : ¬ ∀ᶠ z in 𝓝 z₀, f z - f z₀ = 0 := by
    intro h
    have hN' : ∀ᶠ z in 𝓝[≠] z₀, z ∈ N := nhdsWithin_le_nhds hN
    have h1 : ∀ᶠ z in 𝓝[≠] z₀, z ∈ N ∧ f z - f z₀ = 0 ∧ z ≠ z₀ :=
      hN'.and
        ((h.filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin)
    obtain ⟨z, h2, h3, h4⟩ := h1.exists
    exact h4 (hinj h2 (mem_of_mem_nhds hN) (sub_eq_zero.1 h3))
  obtain ⟨n, g, hg, hg0, hfg⟩ := (hf'.exists_eventuallyEq_pow_smul_ne_zero_iff).2 hne
  have hn0 : n ≠ 0 := by
    rintro rfl
    have := hfg.self_of_nhds
    simp only [sub_self, pow_zero, one_smul] at this
    exact hg0 this.symm
  have hn1 : n ≠ 1 := by
    rintro rfl
    have h1 : HasDerivAt (fun z => (z - z₀) ^ 1 • g z) (g z₀) z₀ := by
      have := ((hasDerivAt_id z₀).sub_const z₀).mul hg.differentiableAt.hasDerivAt
      simpa [Pi.mul_def] using this
    have h2 : deriv (fun z => f z - f z₀) z₀ = g z₀ := by
      rw [Filter.EventuallyEq.deriv_eq hfg]; exact h1.deriv
    rw [deriv_sub_const, hd] at h2
    exact hg0 h2.symm
  obtain ⟨c, hc⟩ : ∃ c : ℂ, c ^ n = g z₀ := IsAlgClosed.exists_pow_nat_eq _ (Nat.pos_of_ne_zero hn0)
  have hc0 : c ≠ 0 := by rintro rfl; rw [zero_pow hn0] at hc; exact hg0 hc.symm
  -- `φ ^ n = f - f z₀` with `φ` locally invertible
  set φ : ℂ → ℂ := fun z => (z - z₀) * (c * (g z / g z₀) ^ ((n : ℂ)⁻¹)) with hφ
  have hslit : g z₀ / g z₀ ∈ slitPlane := by rw [div_self hg0]; exact one_mem_slitPlane
  have hra : AnalyticAt ℂ (fun z => c * (g z / g z₀) ^ ((n : ℂ)⁻¹)) z₀ :=
    analyticAt_const.mul ((hg.div analyticAt_const hg0).cpow analyticAt_const hslit)
  have hφa : AnalyticAt ℂ φ z₀ := (analyticAt_id.sub analyticAt_const).mul hra
  have hφd : HasDerivAt φ c z₀ := by
    have := ((hasDerivAt_id z₀).sub_const z₀).mul hra.differentiableAt.hasDerivAt
    simpa [hφ, div_self hg0, Pi.mul_def] using this
  have hφs : HasStrictDerivAt φ c z₀ := by
    have := hφa.hasStrictDerivAt; rwa [hφd.deriv] at this
  have hφ0 : φ z₀ = 0 := by simp [hφ]
  have hpow : ∀ᶠ z in 𝓝 z₀, φ z ^ n = f z - f z₀ := by
    filter_upwards [hfg] with z hz
    rw [hz, hφ]
    simp only [mul_pow, smul_eq_mul]
    rw [hc, ← cpow_nat_mul, mul_inv_cancel₀ (by exact_mod_cast hn0), cpow_one,
      mul_div_cancel₀ _ hg0]
  have hmap : map φ (𝓝 z₀) = 𝓝 0 := by rw [← hφ0]; exact hφs.map_nhds_eq hc0
  have himg : φ '' (N ∩ {z | φ z ^ n = f z - f z₀}) ∈ 𝓝 (0 : ℂ) := by
    rw [← hmap]; exact image_mem_map (inter_mem hN hpow)
  set ω : ℂ := exp (2 * Real.pi * I / n) with hω
  have hprim : IsPrimitiveRoot ω n := isPrimitiveRoot_exp n hn0
  have hω1 : ω ≠ 1 := hprim.ne_one (by omega)
  have hmul : Tendsto (fun u : ℂ => ω * u) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_const_mul ω).tendsto 0
  have h1 : ∀ᶠ u in 𝓝[≠] (0 : ℂ), u ∈ φ '' (N ∩ {z | φ z ^ n = f z - f z₀}) ∧
      ω * u ∈ φ '' (N ∩ {z | φ z ^ n = f z - f z₀}) ∧ u ≠ 0 :=
    (Filter.Eventually.filter_mono nhdsWithin_le_nhds himg).and
      ((Filter.Eventually.filter_mono nhdsWithin_le_nhds (hmul himg)).and self_mem_nhdsWithin)
  obtain ⟨u, ⟨x, ⟨hxN, hx⟩, hxu⟩, ⟨y, ⟨hyN, hy⟩, hyu⟩, hu⟩ := h1.exists
  have hxy : f x = f y := by
    simp only [mem_ofPred_eq] at hx hy
    rw [hxu] at hx
    rw [hyu, mul_pow, hprim.pow_eq_one, one_mul] at hy
    linear_combination hy - hx
  have := hinj hxN hyN hxy
  rw [← this, hxu] at hyu
  exact hω1 (mul_right_cancel₀ hu (by rw [one_mul]; exact hyu.symm))

/-- An entire function with an entire (even only continuous) inverse which commutes with
`z ↦ z + 1` is a translation. -/
theorem eq_add_const_of_inverse {q r : ℂ → ℂ} (hq : Differentiable ℂ q) (hr : Continuous r)
    (hrq : ∀ z, r (q z) = z) (hqr : ∀ z, q (r z) = z) (hs : ∀ z, q (z + 1) = q z + 1) (z : ℂ) :
    q z = z + q 0 := by
  let e : ℂ ≃ₜ ℂ := ⟨⟨q, r, hrq, hqr⟩, hq.continuous, hr⟩
  have hlim : Tendsto q (Bornology.cobounded ℂ) (Bornology.cobounded ℂ) := by
    have h := e.isClosedEmbedding.tendsto_cocompact
    rw [← Metric.cobounded_eq_cocompact] at h
    exact h
  -- the function at infinity
  set g : ℂ → ℂ := fun u => if u = 0 then 0 else (q u⁻¹)⁻¹ with hg
  have hgne : ∀ u ≠ 0, g u = (q u⁻¹)⁻¹ := fun u hu => by simp [hg, hu]
  have hinv : Tendsto (fun u : ℂ => q u⁻¹) (𝓝[≠] 0) (Bornology.cobounded ℂ) :=
    hlim.comp tendsto_inv₀_nhdsNE_zero
  have hg0 : Tendsto g (𝓝[≠] 0) (𝓝 0) := by
    refine (tendsto_inv₀_cobounded.comp hinv).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with u hu
    rw [hgne u hu]; rfl
  have hcont : ContinuousAt g 0 := by
    rw [continuousAt_iff_punctured_nhds]
    simpa [hg] using hg0
  have hnz : ∀ᶠ u in 𝓝[≠] (0 : ℂ), q u⁻¹ ≠ 0 :=
    hinv.eventually (Bornology.eventually_ne_cobounded 0)
  have hda : ∀ᶠ u in 𝓝[≠] (0 : ℂ), DifferentiableAt ℂ g u := by
    filter_upwards [hnz, self_mem_nhdsWithin] with u h1 h2
    have h2' : u ≠ 0 := h2
    have : DifferentiableAt ℂ (fun u => (q u⁻¹)⁻¹) u :=
      ((hq _).comp u (differentiableAt_inv h2')).inv h1
    refine this.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ne.mem_nhds h2'] with v hv using hgne v hv
  have han : AnalyticAt ℂ g 0 :=
    analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt hda hcont
  have hne : ¬ ∀ᶠ u in 𝓝 (0 : ℂ), g u = 0 := by
    intro h
    obtain ⟨u, h1, h2, h3⟩ := ((h.filter_mono nhdsWithin_le_nhds).and
      (hnz.and (self_mem_nhdsWithin : ∀ᶠ u in 𝓝[≠] (0 : ℂ), u ≠ 0))).exists
    rw [hgne u h3] at h1
    exact h2 (inv_eq_zero.1 h1)
  obtain ⟨n, h, hh, hh0, hgh⟩ := (han.exists_eventuallyEq_pow_smul_ne_zero_iff).2 hne
  have hhn : ∀ᶠ u in 𝓝 (0 : ℂ), ‖h 0‖ / 2 < ‖h u‖ :=
    hh.continuousAt.norm.eventually (lt_mem_nhds (half_lt_self (norm_pos_iff.2 hh0)))
  have hgrow : ∀ᶠ z in Bornology.cobounded ℂ, ‖q z‖ ≤ 2 / ‖h 0‖ * ‖z‖ ^ n := by
    have h1 := (tendsto_inv₀_cobounded (α := ℂ)).eventually (hgh.and hhn)
    filter_upwards [h1, Bornology.eventually_ne_cobounded (0 : ℂ)] with z hz hz0
    obtain ⟨h2, h3⟩ := hz
    rw [hgne _ (inv_ne_zero hz0), inv_inv] at h2
    have h4 : 0 < ‖h 0‖ := norm_pos_iff.2 hh0
    have h5 : ‖q z‖⁻¹ = (‖z‖ ^ n)⁻¹ * ‖h z⁻¹‖ := by
      rw [← norm_inv, h2]; simp
    have h6 : ‖q z‖ = ‖z‖ ^ n * ‖h z⁻¹‖⁻¹ := by
      rw [← inv_inv ‖q z‖, h5, mul_inv, inv_inv]
    rw [h6, mul_comm]
    gcongr
    rw [show 2 / ‖h 0‖ = (‖h 0‖ / 2)⁻¹ by rw [inv_div]]
    exact inv_anti₀ (by positivity) h3.le
  obtain ⟨a, ha⟩ := entire_eq_sum_of_littleO hq n (by
    intro ε hε
    rw [← comap_norm_atTop, eventually_comap] at hgrow
    obtain ⟨R, hR⟩ := eventually_atTop.1 hgrow
    refine ⟨max R (2 / ‖h 0‖ / ε), fun z hz => ?_⟩
    refine (hR _ ((le_max_left _ _).trans hz) z rfl).trans ?_
    have h1 : 2 / ‖h 0‖ ≤ ε * ‖z‖ := (div_le_iff₀' hε).1 ((le_max_right _ _).trans hz)
    calc _ ≤ ε * ‖z‖ * ‖z‖ ^ n := by gcongr
      _ = _ := by ring)
  -- `q z - z` is a polynomial which is constant on the natural numbers
  set P : Polynomial ℂ := (∑ i ∈ Finset.range (n + 1), Polynomial.C (a i) * Polynomial.X ^ i)
    - Polynomial.X with hP
  have hPe : ∀ z, P.eval z = q z - z := fun z => by
    rw [ha z, hP]
    simp only [← Polynomial.coe_evalRingHom, map_sub, map_sum, map_mul, map_pow]
    simp only [Polynomial.coe_evalRingHom, Polynomial.eval_C, Polynomial.eval_X]
  have hnat : ∀ k : ℕ, q k = q 0 + k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => push_cast; rw [hs, ih]; ring
  have hPc : P = Polynomial.C (q 0) := by
    refine Polynomial.eq_of_infinite_eval_eq _ _
      ((infinite_range_of_injective (Nat.cast_injective (R := ℂ))).mono ?_)
    rintro _ ⟨k, rfl⟩
    simp [hPe, hnat]
  have := hPe z
  rw [hPc, Polynomial.eval_C] at this
  linear_combination -this

/-! ### Sickles and Abel functions -/

/-- The parameter interval `(-1, 1)` of a boundary arc. -/
abbrev J : Set ℝ := Ioo (-1) 1

/-- The sickle `H = γ ∪ C ∪ F ∘ γ` as a set. -/
def sickle (F : ℂ → ℂ) (γ : ℝ → ℂ) (C : Set ℂ) : Set ℂ := γ '' J ∪ C ∪ (F ∘ γ) '' J

/-- The sickle `H = γ ∪ C ∪ F ∘ γ` of an initial curve `γ` of `F` (Definition 3 of the article),
reduced to the properties which the proof uses. In the article `C` is the inner component of the
Jordan curve formed by `γ`, `F ∘ γ` and two fixed points of `F`. -/
structure Sickle (F : ℂ → ℂ) (γ : ℝ → ℂ) (C : Set ℂ) : Prop where
  isOpen : IsOpen C
  cont : ContinuousOn γ J
  inj : InjOn γ J
  analytic : ∀ t ∈ J, AnalyticAt ℂ F (γ t)
  deriv_ne : ∀ t ∈ J, deriv F (γ t) ≠ 0
  /-- `F` maps the outer side of `γ` to the inner side of `F ∘ γ`. -/
  sides : ∀ t ∈ J, ∀ᶠ x in 𝓝 (γ t),
    x ∈ sickle F γ C ∨ F x ∈ sickle F γ C

/-- `α` is a holomorphic Abel function of `F` on `H`. -/
structure IsAbel (F : ℂ → ℂ) (H : Set ℂ) (α : ℂ → ℂ) : Prop where
  analytic : AnalyticOnNhd ℂ α H
  abel : ∀ z ∈ H, F z ∈ H → α (F z) = α z + 1

/-- Criterion 1 of the article, with the tiling property `tile` made explicit. -/
structure Criterion (F : ℂ → ℂ) (H : Set ℂ) (α : ℂ → ℂ) : Prop extends IsAbel F H α where
  inj : InjOn α H
  cover : ∀ w, ∃ z ∈ H, ∃ k : ℤ, w = α z + k
  tile : ∀ z ∈ H, ∀ w ∈ H, ∀ n : ℕ, 1 ≤ n → α w = α z + n → n = 1 ∧ w = F z

variable {F : ℂ → ℂ} {γ : ℝ → ℂ} {C : Set ℂ} {α β : ℂ → ℂ}

lemma Sickle.left_mem {t : ℝ} (ht : t ∈ J) : γ t ∈ sickle F γ C :=
  Or.inl (Or.inl ⟨t, ht, rfl⟩)

lemma Sickle.right_mem {t : ℝ} (ht : t ∈ J) : F (γ t) ∈ sickle F γ C := Or.inr ⟨t, ht, rfl⟩

/-- The Abel equation, assumed on the sickle only, holds in a neighbourhood of the arc `γ`. -/
lemma Sickle.abel_near (S : Sickle F γ C) (hα : IsAbel F (sickle F γ C) α) {t : ℝ} (ht : t ∈ J) :
    ∀ᶠ x in 𝓝 (γ t), α (F x) = α x + 1 := by
  have h1 : AnalyticAt ℂ (fun x => α (F x) - (α x + 1)) (γ t) :=
    (AnalyticAt.comp (hα.analytic _ (Sickle.right_mem ht)) (S.analytic t ht)).sub
      ((hα.analytic _ (Sickle.left_mem ht)).add analyticAt_const)
  have hJ : J ∈ 𝓝 t := isOpen_Ioo.mem_nhds ht
  have hT : Tendsto γ (𝓝[≠] t) (𝓝[≠] (γ t)) := by
    refine tendsto_nhdsWithin_iff.2
      ⟨((S.cont.continuousAt hJ).tendsto).mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [nhdsWithin_le_nhds hJ, self_mem_nhdsWithin] with s hs hst h
    exact hst (S.inj hs ht h)
  have h2 : ∃ᶠ x in 𝓝[≠] (γ t), α (F x) - (α x + 1) = 0 := by
    refine hT.frequently (Eventually.frequently ?_)
    filter_upwards [nhdsWithin_le_nhds hJ] with s hs
    rw [hα.abel _ (Sickle.left_mem hs) (Sickle.right_mem hs), sub_self]
  filter_upwards [h1.frequently_zero_iff_eventually_zero.1 h2] with x hx
  exact sub_eq_zero.1 hx

/-- **Transfer.** If `α` satisfies the criterion, every other holomorphic Abel function `β` on the
sickle is `q ∘ α` with an entire function `q` that commutes with `z ↦ z + 1`. -/
theorem exists_entire_transfer (S : Sickle F γ C) (hα : Criterion F (sickle F γ C) α)
    (hβ : IsAbel F (sickle F γ C) β) :
    ∃ q : ℂ → ℂ, Differentiable ℂ q ∧ (∀ z, q (z + 1) = q z + 1) ∧
      ∀ z ∈ sickle F γ C, β z = q (α z) := by
  set H := sickle F γ C with hH
  have wd1 : ∀ z ∈ H, ∀ z' ∈ H, ∀ k k' : ℤ, k' < k → α z + k = α z' + k' →
      β z + k = β z' + k' := by
    intro z hz z' hz' k k' hk h
    obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.2 hk.le)
    have hc : (k : ℂ) = k' + n := by
      have : k = k' + n := by omega
      rw [this]; push_cast; ring
    obtain ⟨rfl, rfl⟩ := hα.tile z hz z' hz' n (by omega) (by linear_combination -h + hc)
    rw [hβ.abel z hz hz', hc]; push_cast; ring
  have wd : ∀ z ∈ H, ∀ z' ∈ H, ∀ k k' : ℤ, α z + k = α z' + k' → β z + k = β z' + k' := by
    intro z hz z' hz' k k' h
    rcases lt_trichotomy k' k with hk | rfl | hk
    · exact wd1 z hz z' hz' k k' hk h
    · rw [hα.inj hz hz' (add_right_cancel h)]
    · exact (wd1 z' hz' z hz k' k hk h.symm).symm
  choose p hpH m hm using hα.cover
  set q : ℂ → ℂ := fun w => β (p w) + m w with hq
  have key : ∀ z ∈ H, ∀ k : ℤ, q (α z + k) = β z + k := fun z hz k =>
    wd _ (hpH _) z hz _ k (hm (α z + k)).symm
  -- differentiability at `α z + k` from local data at `z`
  have loc : ∀ z ∈ H, ∀ k : ℤ, (∃ N ∈ 𝓝 z, InjOn α N) →
      (∀ᶠ x in 𝓝 z, q (α x + k) = β x + k) → DifferentiableAt ℂ q (α z + k) := by
    rintro z hz k ⟨N, hN, hinj⟩ hev
    have hd := deriv_ne_zero_of_injOn_nhds (hα.analytic z hz) hN hinj
    have hs := (hα.analytic z hz).hasStrictDerivAt
    set ι := hs.localInverse α _ z hd with hι
    have hι0 : ι (α z) = z := HasStrictFDerivAt.localInverse_apply_image _
    have hιd : HasStrictDerivAt ι (deriv α z)⁻¹ (α z) := hs.to_localInverse hd
    have hr : ∀ᶠ w in 𝓝 (α z), α (ι w) = w := HasStrictFDerivAt.eventually_right_inverse _
    have hb : DifferentiableAt ℂ (fun w => β (ι w) + k) (α z) := by
      refine DifferentiableAt.add_const _ (DifferentiableAt.comp (α z) ?_
        hιd.hasDerivAt.differentiableAt)
      rw [hι0]; exact (hβ.analytic z hz).differentiableAt
    have hc : ∀ᶠ w in 𝓝 (α z), q (w + k) = β (ι w) + k := by
      have ht : Tendsto ι (𝓝 (α z)) (𝓝 z) := by
        have := hιd.hasDerivAt.continuousAt.tendsto; rwa [hι0] at this
      filter_upwards [ht.eventually hev, hr] with w h1 h2
      rwa [h2] at h1
    have h1 : DifferentiableAt ℂ (fun w => q (w + k)) (α z) := hb.congr_of_eventuallyEq hc
    have h2 : DifferentiableAt ℂ (fun w => q (w + k)) (α z + k - k) := by
      rwa [add_sub_cancel_right]
    have h3 : DifferentiableAt ℂ (fun w => q (w - k + k)) (α z + k) :=
      DifferentiableAt.comp (g := fun w => q (w + k)) (f := fun w : ℂ => w - k) (α z + k) h2
        (differentiableAt_fun_id.sub_const (k : ℂ))
    exact h3.congr_of_eventuallyEq (Eventually.of_forall fun w => by
      change q w = q (w - k + k)
      rw [sub_add_cancel])
  have hC : ∀ z ∈ C, ∀ k : ℤ, DifferentiableAt ℂ q (α z + k) := by
    intro z hz k
    have hN : H ∈ 𝓝 z := mem_of_superset (S.isOpen.mem_nhds hz) fun x hx => Or.inl (Or.inr hx)
    exact loc z (Or.inl (Or.inr hz)) k ⟨H, hN, hα.inj⟩ (by filter_upwards [hN] with x hx using key x hx k)
  have hγ : ∀ t ∈ J, ∀ k : ℤ, DifferentiableAt ℂ q (α (γ t) + k) := by
    intro t ht k
    have ea := S.abel_near hα.toIsAbel ht
    have eb := S.abel_near hβ ht
    have es : ∀ᶠ x in 𝓝 (γ t), x ∈ H ∨ F x ∈ H := S.sides t ht
    obtain ⟨M, hM, hFM⟩ : ∃ M ∈ 𝓝 (γ t), InjOn F M := by
      have hs := (S.analytic t ht).hasStrictDerivAt
      have hl := HasStrictFDerivAt.eventually_left_inverse
        (hs.hasStrictFDerivAt_equiv (S.deriv_ne t ht))
      exact ⟨_, hl, fun x hx y hy hxy => by
        rw [← show _ = x from hx, ← show _ = y from hy, hxy]⟩
    refine loc (γ t) (Sickle.left_mem ht) k ⟨_, inter_mem hM (inter_mem ea es), ?_⟩ ?_
    · rintro x ⟨hxM, hxa, hx⟩ y ⟨hyM, hya, hy⟩ hxy
      simp only [mem_ofPred_eq] at hxa hya hx hy
      refine hFM hxM hyM ?_
      rcases hx with hx | hx <;> rcases hy with hy | hy
      · rw [hα.inj hx hy hxy]
      · exact (hα.tile x hx _ hy 1 le_rfl (by rw [hya, hxy]; simp)).2.symm
      · exact (hα.tile y hy _ hx 1 le_rfl (by rw [hxa, hxy]; simp)).2
      · exact hα.inj hx hy (by rw [hxa, hya, hxy])
    · filter_upwards [ea, eb, es] with x h1 h2 h3
      rcases h3 with h3 | h3
      · exact key x h3 k
      · have := key _ h3 (k - 1)
        rw [h1, h2] at this
        push_cast at this
        rw [show α x + 1 + ((k : ℂ) - 1) = α x + k by ring] at this
        rw [this]; ring
  refine ⟨q, fun w => ?_, fun w => ?_, fun z hz => by simpa using (key z hz 0).symm⟩
  · obtain ⟨z, hz, k, rfl⟩ := hα.cover w
    rcases hz with (⟨t, ht, rfl⟩ | hz) | ⟨t, ht, rfl⟩
    · exact hγ t ht k
    · exact hC z hz k
    · have h := hγ t ht (k + 1)
      have e : α (F (γ t)) = α (γ t) + 1 :=
        hα.abel _ (Sickle.left_mem ht) (Sickle.right_mem ht)
      simp only [Function.comp_apply]
      rw [e]
      push_cast at h
      rwa [show α (γ t) + 1 + (k : ℂ) = α (γ t) + (k + 1) by ring]
  · obtain ⟨z, hz, k, rfl⟩ := hα.cover w
    have h := key z hz (k + 1)
    push_cast at h
    rw [add_assoc, h, key z hz k]; ring

/-- An entire function given on `α(H)` and commuting with `z ↦ z + 1` is determined on `ℂ`. -/
private lemma left_inverse_of_cover {H : Set ℂ} {q r : ℂ → ℂ} (hα : Criterion F H α)
    (hq : ∀ z, q (z + 1) = q z + 1) (hr : ∀ z, r (z + 1) = r z + 1)
    (h : ∀ z ∈ H, r (q (α z)) = α z) (w : ℂ) : r (q w) = w := by
  have hper : Function.Periodic (fun w => r (q w) - w) 1 := fun w => by
    simp only [hq, hr]; ring
  obtain ⟨z, hz, k, rfl⟩ := hα.cover w
  have := (hper.int_mul k) (α z)
  simp only [mul_one, h z hz, sub_self] at this
  exact sub_eq_zero.1 this

/-- **Uniqueness up to a constant** (Theorem 1 of the article without normalisation). -/
theorem Criterion.eq_add_const (S : Sickle F γ C) (hα : Criterion F (sickle F γ C) α)
    (hβ : Criterion F (sickle F γ C) β) : ∃ c, ∀ z ∈ sickle F γ C, β z = α z + c := by
  obtain ⟨q, hq, hq1, hqα⟩ := exists_entire_transfer S hα hβ.toIsAbel
  obtain ⟨r, hr, hr1, hrβ⟩ := exists_entire_transfer S hβ hα.toIsAbel
  have hrq := left_inverse_of_cover hα hq1 hr1 fun z hz => by rw [← hqα z hz, ← hrβ z hz]
  have hqr := left_inverse_of_cover hβ hr1 hq1 fun z hz => by rw [← hrβ z hz, ← hqα z hz]
  exact ⟨q 0, fun z hz => by
    rw [hqα z hz, eq_add_const_of_inverse hq hr.continuous hrq hqr hq1]⟩

/-- **Theorem 1 of the article.** At most one Abel function with `α d = 0` satisfies the
criterion on a given sickle. -/
theorem Criterion.unique (S : Sickle F γ C) (hα : Criterion F (sickle F γ C) α)
    (hβ : Criterion F (sickle F γ C) β) {d : ℂ} (hd : d ∈ sickle F γ C) (h : α d = β d) :
    EqOn α β (sickle F γ C) := by
  obtain ⟨c, hc⟩ := hα.eq_add_const S hβ
  have : c = 0 := by linear_combination -hc d hd - h
  exact fun z hz => by rw [hc z hz, this, add_zero]

/-- **Theorem 2 of the article.** The two sickles may be different: two Abel functions on a common
domain `D`, each satisfying the criterion on some sickle inside `D`, differ by a constant. -/
theorem Criterion.eq_add_const_of_domain {γ' : ℝ → ℂ} {C' D : Set ℂ}
    (S : Sickle F γ C) (S' : Sickle F γ' C') (hD : IsPreconnected D)
    (hC : C.Nonempty) (hC' : C'.Nonempty)
    (hHD : sickle F γ C ⊆ D) (hHD' : sickle F γ' C' ⊆ D)
    (aα : IsAbel F D α) (aβ : IsAbel F D β)
    (hα : Criterion F (sickle F γ C) α) (hβ : Criterion F (sickle F γ' C') β) :
    ∃ c, ∀ z ∈ D, β z = α z + c := by
  have res : ∀ {E : Set ℂ} {f : ℂ → ℂ}, E ⊆ D → IsAbel F D f → IsAbel F E f := fun hE hf =>
    ⟨fun z hz => hf.analytic z (hE hz), fun z hz hz' => hf.abel z (hE hz) (hE hz')⟩
  obtain ⟨q, hq, hq1, hqα⟩ := exists_entire_transfer S hα (res hHD aβ)
  obtain ⟨r, hr, hr1, hrβ⟩ := exists_entire_transfer S' hβ (res hHD' aα)
  have ext : ∀ {f g p : ℂ → ℂ} {G : Set ℂ}, IsAbel F D f → IsAbel F D g → Differentiable ℂ p →
      IsOpen G → G.Nonempty → G ⊆ D → (∀ z ∈ G, g z = p (f z)) → ∀ z ∈ D, g z = p (f z) := by
    intro f g p G hf hg hp hG ⟨x, hx⟩ hGD h
    exact hg.analytic.eqOn_of_preconnected_of_eventuallyEq
      (fun z hz => (hp.analyticAt _).comp (hf.analytic z hz)) hD (hGD hx)
      (by filter_upwards [hG.mem_nhds hx] with z hz using h z hz)
  have h1 := ext aα aβ hq S.isOpen hC (fun z hz => hHD (Or.inl (Or.inr hz)))
    fun z hz => hqα z (Or.inl (Or.inr hz))
  have h2 := ext aβ aα hr S'.isOpen hC' (fun z hz => hHD' (Or.inl (Or.inr hz)))
    fun z hz => hrβ z (Or.inl (Or.inr hz))
  have hrq := left_inverse_of_cover hα hq1 hr1 fun z hz => by
    rw [← h1 z (hHD hz), ← h2 z (hHD hz)]
  have hqr := left_inverse_of_cover hβ hr1 hq1 fun z hz => by
    rw [← h2 z (hHD' hz), ← h1 z (hHD' hz)]
  exact ⟨q 0, fun z hz => by
    rw [h1 z hz, eq_add_const_of_inverse hq hr.continuous hrq hqr hq1]⟩

/-- **Boundedness on the sickle.** Let `α` satisfy the criterion and let `β` be any holomorphic
Abel function on the sickle, not assumed injective. If `Re (β - α)` is bounded above on the
sickle, then `β - α` is constant. -/
theorem Criterion.eq_add_const_of_re_le (S : Sickle F γ C) (hα : Criterion F (sickle F γ C) α)
    (hβ : IsAbel F (sickle F γ C) β) {M : ℝ}
    (hM : ∀ z ∈ sickle F γ C, (β z - α z).re ≤ M) :
    ∃ c, ∀ z ∈ sickle F γ C, β z = α z + c := by
  obtain ⟨q, hq, hq1, hqα⟩ := exists_entire_transfer S hα hβ
  have hper : Function.Periodic (fun w => q w - w) 1 := fun w => by simp only [hq1]; ring
  have hbd : ∀ w, (q w - w).re ≤ M := by
    intro w
    obtain ⟨z, hz, k, rfl⟩ := hα.cover w
    have := (hper.int_mul k) (α z)
    simp only [mul_one] at this
    rw [this, ← hqα z hz]
    exact hM z hz
  have hd : Differentiable ℂ fun w => q w - w := hq.sub differentiable_id
  have hexp : ∀ w, exp (q w - w) = exp (q 0 - 0) := fun w =>
    hd.cexp.apply_eq_apply_of_bounded (isBounded_iff_forall_norm_le.2 ⟨Real.exp M, by
      rintro _ ⟨w, rfl⟩
      rw [norm_exp]; exact Real.exp_le_exp.2 (hbd w)⟩) w 0
  have hder : ∀ w, deriv (fun w => q w - w) w = 0 := by
    intro w
    have h1 : HasDerivAt (fun w => exp (q w - w)) _ w := (hd w).hasDerivAt.cexp
    have h2 : (fun w => exp (q w - w)) = fun _ => exp (q 0 - 0) := funext hexp
    rw [h2] at h1
    exact (mul_eq_zero.1 (h1.unique (hasDerivAt_const w _))).resolve_left (exp_ne_zero _)
  refine ⟨q 0, fun z hz => ?_⟩
  have := is_const_of_deriv_eq_zero hd hder (α z) 0
  rw [hqα z hz]
  linear_combination this

/-- Version of `Criterion.eq_add_const_of_re_le` with a bound on `|β - α|`. -/
theorem Criterion.eq_add_const_of_bounded (S : Sickle F γ C) (hα : Criterion F (sickle F γ C) α)
    (hβ : IsAbel F (sickle F γ C) β) {M : ℝ} (hM : ∀ z ∈ sickle F γ C, ‖β z - α z‖ ≤ M) :
    ∃ c, ∀ z ∈ sickle F γ C, β z = α z + c :=
  hα.eq_add_const_of_re_le S hβ fun z hz => (re_le_norm _).trans (hM z hz)

end UniqueRecurrences
