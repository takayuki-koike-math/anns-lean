module

public import ANNS.ChapterIII.ConformalProduct

/-! # ANNS III.2.76. The actual smooth Riemannian metric on the tangent bundle of the model. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 950000
namespace ANNS.ChapterIII.Pluriharmonic.Metrics

open Complex ComplexTangent Wirtinger Levi Filter Set Metric
open scoped Topology ContDiff ComplexConjugate Classical

open OneOne FubiniStudy

variable {n : ℕ}

set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 65536
set_option maxHeartbeats 1900000

open Bundle Bornology ANNS.GreeneWu ANNS.EllipticLocal
open scoped Manifold Bundle

set_option backward.defeqAttrib.useBackward true

def conformal : ContMDiffRiemannianMetric 𝓘(ℝ,R4) ∞ R4
    (fun x : R4 ↦ TangentSpace 𝓘(ℝ,R4) x) := by
  refine {
    inner := fun x ↦ productAt x
    symm := product_symm
    pos := product_positive
    isVonNBounded := product_bounded
    contMDiff := ?_ }
  intro a
  rw [contMDiffAt_hom_bundle]
  refine ⟨contMDiffAt_id,?_⟩
  have ht : ContMDiff 𝓘(ℝ,R4) 𝓘(ℝ,R4 →L[ℝ] R4 →L[ℝ] ℝ) ∞ productAt :=
    contMDiff_iff_contDiff.mpr product_smooth
  apply (ht a).congr_of_eventuallyEq
  apply Eventually.of_forall
  intro x
  have hx : x ∈ (chartAt R4 a).source := mem_univ _
  ext v w
  rw [inCoordinates_apply_eq₂ hx hx (mem_univ x)]
  simp only [Trivial.fiberBundle_trivializationAt',Trivial.linearMapAt_trivialization,
    LinearMap.id_apply]
  simp only [← (trivializationAt R4 (TangentSpace 𝓘(ℝ,R4)) a).symmL_apply (R := ℝ) hx]
  change productAt x ((trivializationAt R4 (TangentSpace 𝓘(ℝ,R4)) a).symmL ℝ x v)
    ((trivializationAt R4 (TangentSpace 𝓘(ℝ,R4)) a).symmL ℝ x w) = productAt x v w
  rw [TangentBundle.symmL_model_space]
  rfl

abbrev bundle : RiemannianBundle (fun x : R4 ↦ TangentSpace 𝓘(ℝ,R4) x) :=
  ⟨conformal.toRiemannianMetric⟩

attribute [local instance] bundle

theorem bundle_inner (x : R4) (v w : TangentSpace 𝓘(ℝ,R4) x) :
    inner ℝ v w = productAt x v w := rfl

end ANNS.ChapterIII.Pluriharmonic.Metrics
