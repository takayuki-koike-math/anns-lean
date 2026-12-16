module

public import ANNS.ChapterII.LocalDRCompactIntegration

/-! # ANNS II.3.65, II.3.73. Comparison on representatives before passing to the sheaf model. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.LocalDeRham

open FunctionRegularity SheafModules NativeFixedIntegration
open scoped ContDiff Manifold
variable {J B : Type} {M : TopCat.{0}} {n : ℕ} [ChartedSpace (Fin n → ℝ) M]
    [IsManifold 𝓘(ℝ,Fin n → ℝ) ∞ M] [T2Space M] [SigmaCompactSpace M]
    [Group B] [TopologicalSpace B] {r : ℕ} [DistribMulAction B (Fin r → ℂ)]
    [SMulCommClass B ℂ (Fin r → ℂ)] [ContinuousSMul B (Fin r → ℂ)]
    (c : CousinData.Cocycle J M B) (hc : c.IsFlat)
    (A : SmoothBundle.AdaptedCenters (E := Fin n → ℝ)
      (Fin r → ℂ) (c.NativeFiber (F := Fin r → ℂ) hc))
    (O : OrientedAtlasIntegral.OrientedCover A.chart) (K : CompactExhaustion M)

namespace Supported

def classOf (q : ℕ) (x : cycles c hc A q) : CompactDeRham c hc A q :=
  NonnegativeCohomology.classOf (C := fun p ↦ ↥(Forms.compact A p))
    (compactD c hc A) (compactD_square c hc A) q x

theorem classOf_surjective (q : ℕ) : Function.Surjective (classOf c hc A q) :=
  by
    intro x
    obtain ⟨y,rfl⟩ := (compactFormComparison c hc A q).surjective x
    obtain ⟨z,rfl⟩ := Submodule.Quotient.mk_surjective _ y
    refine ⟨⟨Forms.compactEquiv A q z.val,?_⟩,rfl⟩
    exact congrArg (Forms.compactEquiv A (q+1)) z.property

theorem formula73_representative (q : ℕ) (x : cycles c hc A q) :
    formula73 c hc A O K q (classOf c hc A q x) =
      IntegerCochain.homologyClass (fullComplex c hc A) q (integrateCycle c hc A O K q x) := by
  apply (compactCurrentComparison c hc A q).injective
  rw [formula73_apply,compactCurrentComparison,LinearEquiv.trans_apply,
    IntegerCochain.homologyEquiv_homologyClass]
  let z : NonnegativeCohomology.cycles (forms c hc A).δc q :=
    ⟨(Forms.compactEquiv A q).symm x.val,congrArg (Forms.compactEquiv A (q+1)).symm x.property⟩
  let y := NonnegativeCohomology.cyclesMap (forms c hc A).δc (currents c hc A).δc
    (integration c hc A O K).onCompact (integration c hc A O K).comm_compact q z
  let y' := NonnegativeCohomology.cyclesMap
    (IntegerCochain.d (fullComplex c hc A)) (currents c hc A).δc
    (fun i ↦ (restrictionEquiv c hc A i).toLinearMap) (restrictionEquiv_d c hc A)
    q (integrateCycle c hc A O K q x)
  have e : y = y' := Subtype.ext (restriction c hc A O K q x.val).symm
  exact congrArg (NonnegativeCohomology.classOf _ (currents c hc A).sqc q) e

end Supported

end ANNS.ChapterII.LocalDeRham
