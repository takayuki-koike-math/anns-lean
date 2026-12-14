module

public import ANNS.ChapterI.EllipticBesselJets

/-! # Finite Sobolev order of every continuous distribution on a compact stage

The diagonal sequence uses a single exponent for any finite system of distributions.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Topology MeasureTheory
open scoped ContDiff

namespace ANNS.EllipticLocal
open SmoothFields SmoothPartials CoordinatePDE WeakJets CompactSobolev L2Translations

open scoped FourierTransform SchwartzMap RealInnerProductSpace ComplexConjugate
variable {n r m : ℕ} {A : Coefficients n r m} {x : Chart n}


open TopologicalSpace
variable (K : Compacts (Chart n))

def stageBessel (k : ℕ) : SmoothSupported.Space K →ₗ[ℂ] L2Chart n where
  toFun f := besselL2 k (stageCut K f)
  map_add' f g := by
    apply (chartFourier n).injective
    rw [map_add]
    apply Lp.ext
    filter_upwards [besselL2_fourier k (stageCut K (f+g)), besselL2_fourier k (stageCut K f),
      besselL2_fourier k (stageCut K g),Lp.coeFn_add
        (chartFourier n (besselL2 k (stageCut K f)))
        (chartFourier n (besselL2 k (stageCut K g)))] with y hv hf hg ha
    have he : liftTest (stageCut K (f+g)) = liftTest (stageCut K f) + liftTest (stageCut K g) :=
      by ext z : 1; rfl
    rw [ha,Pi.add_apply,hv,hf,hg,he,FourierTransform.fourier_add,add_apply,mul_add]
  map_smul' c f := by
    apply (chartFourier n).injective
    rw [RingHom.id_apply,map_smul]
    apply Lp.ext
    filter_upwards [besselL2_fourier k (stageCut K (c • f)), besselL2_fourier k (stageCut K f),
      Lp.coeFn_smul c (chartFourier n (besselL2 k (stageCut K f)))] with y hv hf ha
    have he : liftTest (stageCut K (c • f)) = c • liftTest (stageCut K f) :=
      by ext z : 1; rfl
    rw [ha,Pi.smul_apply,hv,hf,he,FourierTransform.fourier_smul,smul_apply,smul_eq_mul,
      smul_eq_mul,mul_left_comm]

theorem stageBessel_tendsto {f : ℕ → SmoothSupported.Space K}
    (hf : Tendsto (fun k ↦ ‖stageBessel K k (f k)‖) atTop (𝓝 0)) :
    Tendsto f atTop (𝓝 0) := by
  rw [(SmoothSupported.withMultiIndexSeminorms (Pi.basisFun ℝ (Fin n)) K).tendsto_nhds]
  intro j ε hε
  obtain ⟨d,c,_,hc⟩ := bessel_controls_stage K j
  have ht := hf.const_mul c
  rw [mul_zero] at ht
  filter_upwards [eventually_ge_atTop d,ht.eventually (gt_mem_nhds hε)] with k hk he
  rw [sub_zero]
  exact (hc k hk _).trans_lt he

theorem distribution_finite_order {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    (T : SmoothSupported.Space K →L[ℂ] Y) :
    ∃ k : ℕ,0 < k ∧ ∃ c : ℝ,0 ≤ c ∧ ∀ f,‖T f‖ ≤ c * ‖stageBessel K k f‖ := by
  by_contra! h
  have h1 (k : ℕ) : ∃ f,‖T f‖ = 1 ∧ ‖stageBessel K k f‖ ≤ ((k:ℝ)+1)⁻¹ ∨ k = 0 := by
    by_cases hk : k = 0
    · exact ⟨0,Or.inr hk⟩
    obtain ⟨f,hf⟩ := h k (Nat.pos_of_ne_zero hk) (k+1) (by positivity)
    have ht : 0 < ‖T f‖ := lt_of_le_of_lt (by positivity) hf
    refine ⟨((‖T f‖ : ℂ)⁻¹) • f,Or.inl ?_⟩
    simp only [map_smul,norm_smul,norm_inv,Complex.norm_of_nonneg ht.le,inv_mul_cancel₀ ht.ne',
      true_and]
    rw [inv_mul_le_iff₀ ht,← div_eq_mul_inv,le_div_iff₀ (by positivity),mul_comm]
    exact hf.le
  choose f hf using h1
  have he : ∀ᶠ k in atTop,‖T (f k)‖ = 1 ∧ ‖stageBessel K k (f k)‖ ≤ ((k:ℝ)+1)⁻¹ :=
    (eventually_gt_atTop 0).mono fun k hk ↦ (hf k).resolve_right hk.ne'
  have ht := stageBessel_tendsto K (f := f)
    (squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) (he.mono fun _ hx ↦ hx.2)
      (tendsto_atTop_add_const_right atTop (1:ℝ) tendsto_natCast_atTop_atTop).inv_tendsto_atTop)
  have hh := ((T.continuous.tendsto 0).comp ht).norm
  simp only [map_zero,norm_zero] at hh
  exact one_ne_zero (tendsto_nhds_unique
    (tendsto_const_nhds.congr' (he.mono fun _ hx ↦ hx.1.symm)) hh)

end ANNS.EllipticLocal
