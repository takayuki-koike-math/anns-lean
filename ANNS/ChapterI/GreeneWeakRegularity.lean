module

public import ANNS.ChapterI.GreeneLocalHarmonic
public import ANNS.ChapterI.GreeneWeakChartDensity

/-! # Global harmonic representation of order-zero weak solutions on any open set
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


variable {L : Functional M}

theorem Weak.regularity (hμ : IsRiemannianVolume n μ) (hw : Weak n U L)
    (hb : Bounded n U L) (ho : IsOpen U) :
    ∃ f : M → ℝ,Harmonic n U f ∧ ∀ g,Test n U g → L g = ∫ p,f p * g p ∂μ := by
  let := hμ.locallyFinite
  let := hμ.openPos
  choose u hu he using hw.represent_chart hμ hb ho
  let f := fun p ↦ u p p
  let V := fun a ↦ (chartAt (Chart n) a).source ∩ U
  have hv (a) : IsOpen (V a) := (chartAt (Chart n) a).open_source.inter ho
  have hx (p) (hp : p ∈ U) : p ∈ V p := ⟨mem_chart_source _ _,hp⟩
  have eq (a : M) : EqOn f (u a) (V a) := by
    intro p hp
    apply eq_of_tests (n := n) (μ := μ) ((hv p).inter (hv a))
      ((hu p).1.continuousOn.mono inter_subset_left)
      ((hu a).1.continuousOn.mono inter_subset_right) _ (show p ∈ V p ∩ V a from ⟨hx p hp.2,hp⟩)
    intro g hg
    exact (he p g (hg.mono inter_subset_left)).symm.trans (he a g (hg.mono inter_subset_right))
  have hf : Harmonic n U f := harmonic_local fun p hp ↦
    ⟨_,hv p,hx p hp,(hu p).congr (hv p) (eq p)⟩
  refine ⟨f,hf,fun g hg ↦ ?_⟩
  apply Beltrami.localize (n := n) (U := U) (fun b ↦ L b = ∫ p,f p * b p ∂μ) ?_ ?_ ?_ hg
  · simp
  · intro b d hb hd h1 h2
    simp_rw [map_add,Pi.add_apply,mul_add]
    rw [h1,h2,integral_add (hb.integrable_mul ho hf.1.continuousOn)
      (hd.integrable_mul ho hf.1.continuousOn)]
  · intro p hp
    refine ⟨V p,hv p,hx p hp,fun b hb hs ↦ ?_⟩
    rw [he p b ⟨hb.smooth,hb.compact,hs⟩]
    apply integral_congr_ae
    filter_upwards with q
    by_cases hq : q ∈ tsupport b
    · rw [eq p (hs hq)]
    · simp [image_eq_zero_of_notMem_tsupport hq]


end Beltrami

end ANNS.GreeneWu
