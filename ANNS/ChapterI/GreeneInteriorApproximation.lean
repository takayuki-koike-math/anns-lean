module

public import ANNS.ChapterI.GreeneWeakEvaluationBound
public import ANNS.ChapterI.GreeneRungeHilbert

/-! # Control of local approximation error by its ambient Hilbert norm
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Topology Bundle TopologicalSpace MeasureTheory
open scoped ContDiff Manifold

namespace ANNS.GreeneWu
open EllipticLocal CoordinatePDE

namespace Beltrami
open RiemannianDensity ChartTangentMaps SmoothBundle.CoordinateCover IsManifold
open scoped Bundle
variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Chart n) M]
    [IsManifold 𝓘(ℝ,Chart n) ∞ M]
variable {a p : M} {U K : Set M} {f g : M → ℝ} {y : Chart n}
variable [RiemannianBundle (fun p : M ↦ TangentSpace 𝓘(ℝ,Chart n) p)]
variable [IsContMDiffRiemannianBundle 𝓘(ℝ,Chart n) ∞ (Chart n) (fun p : M ↦ TangentSpace 𝓘(ℝ,Chart n) p)]
variable [SigmaCompactSpace M] [T2Space M]
    [IsContinuousRiemannianBundle (Chart n) (fun p : M ↦ TangentSpace 𝓘(ℝ,Chart n) p)]
variable [MeasurableSpace M] [BorelSpace M] {μ : Measure M}


open scoped RealInnerProductSpace
variable {V D : Set M} {z u : Lp ℝ 2 μ}

theorem solves_test (hμ : IsRiemannianVolume n μ)
    (hf : Test n univ f) (hz : EqOn (lap n f) 0 U) : ltwo μ f ∈ solutions n μ U := by
  apply solutions_iff.mpr
  intro g hg
  rw [charge_eq,inner_ltwo (hf.mem hμ) (hg.laplacian.mem hμ),
    ← swap hμ hf (hg.mono (subset_univ _))]
  have he (p) : lap n f p * g p = 0 := by
    by_cases hp : p ∈ tsupport g
    · simp [hz (hg.support hp)]
    · simp [image_eq_zero_of_notMem_tsupport hp]
  simp [he]

omit [SigmaCompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
    [IsContinuousRiemannianBundle (Chart n) (fun p : M ↦ TangentSpace 𝓘(ℝ,Chart n) p)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,Chart n) ∞ (Chart n) (fun p : M ↦ TangentSpace 𝓘(ℝ,Chart n) p)] in
theorem test_outside (hf : Test n Uᶜ f) (p : M) (hp : p ∈ U) :
    f p = 0 ∧ lap n f p = 0 :=
  ⟨image_eq_zero_of_notMem_tsupport (fun h ↦ hf.support h hp),
    image_eq_zero_of_notMem_tsupport (fun h ↦ hf.support (lap_support n f h) hp)⟩

omit [IsContMDiffRiemannianBundle 𝓘(ℝ,Chart n) ∞ (Chart n) (fun p : M ↦ TangentSpace 𝓘(ℝ,Chart n) p)] [T2Space M] in
theorem error_rep (hμ : IsRiemannianVolume n μ) (ho : IsOpen U)
    (hf : Test n univ f) (hg : Test n Uᶜ g)
    {v : M → ℝ} (hv : ContinuousOn v U)
    (hu : ∀ b,Test n U b → charge μ u b = ∫ p,v p * b p ∂μ)
    (b : M → ℝ) (hb : Test n U b) :
    charge μ (ltwo μ f - (u + ltwo μ g)) b = ∫ p,(f p - v p) * b p ∂μ := by
  let := hμ.locallyFinite
  have hh : inner ℝ (ltwo μ g) (ltwo μ b) = 0 := by
    rw [inner_ltwo (hg.mem hμ) (hb.mem hμ)]
    have he (p) : g p * b p = 0 := by
      by_cases hp : p ∈ tsupport b
      · rw [(test_outside (n := n) hg p (hb.support hp)).1,zero_mul]
      · simp [image_eq_zero_of_notMem_tsupport hp]
    simp [he]
  rw [charge_eq,inner_sub_left,inner_add_left,hh,add_zero,inner_ltwo (hf.mem hμ) (hb.mem hμ)]
  simp_rw [sub_mul]
  rw [integral_sub (hb.integrable_mul ho hf.smooth.continuous.continuousOn) (hb.integrable_mul ho hv),
    ← hu b hb]
  rfl


end Beltrami

end ANNS.GreeneWu
