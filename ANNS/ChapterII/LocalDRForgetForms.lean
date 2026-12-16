module

public import ANNS.ChapterII.LocalDRForget
public import ANNS.ChapterII.LocalDRDeRham

/-! # ANNS II.3.65, II.3.73. Forgetting support is the usual inclusion of compactly supported forms. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.LocalDeRham

open FunctionRegularity SheafModules BundleConnection.Primal
open scoped ContDiff Manifold
variable {E J B : Type} {M : TopCat.{0}} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [T2Space M] [SigmaCompactSpace M]
    [Group B] [TopologicalSpace B] {r : ℕ}
    [DistribMulAction B (Fin r → ℂ)] [SMulCommClass B ℂ (Fin r → ℂ)]
    [ContinuousSMul B (Fin r → ℂ)] (c : CousinData.Cocycle J M B) (hc : c.IsFlat)
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin r → ℂ) (c.NativeFiber (F := Fin r → ℂ) hc))

def forgetForms (q : ℕ) : CompactDeRham c hc A q →ₗ[ℂ] FlatPrimalDeRham.Cohomology c hc A q :=
  NonnegativeCohomology.cohomologyMap (C := fun p ↦ ↥(Forms.compact A p))
    (compactD c hc A) (compactD_square c hc A)
    (FlatPrimalDeRham.d c hc A) (FlatPrimalDeRham.d_square c hc A)
    (fun p ↦ (Forms.compact A p).subtype) (compactD_val c hc A) q

theorem forgetForms_classOf (q : ℕ)
    (z : NonnegativeCohomology.cycles (C := fun p ↦ ↥(Forms.compact A p)) (compactD c hc A) q) :
    forgetForms c hc A q (NonnegativeCohomology.classOf _ (compactD_square c hc A) q z) =
      FlatPrimalDeRham.classOf c hc A q ⟨z.val.val,
        (compactD_val c hc A q z.val).symm.trans (congrArg Subtype.val z.property)⟩ := rfl

theorem forget_compactFormComparison (q : ℕ) (x : (forms c hc A).CompactCohomology q) :
    forgetForms c hc A q (compactFormComparison c hc A q x) =
      NativeOpenFlat.topCohomologyEquiv c hc A q ((forms c hc A).forget q x) := by
  obtain ⟨z,rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rfl

theorem forget_forms (q : ℕ) (x : (Hc M q).obj (flatSheaf c hc A)) :
    example_3_65_forms c hc A q ((forgetSupport M q).app (flatSheaf c hc A) x) =
      forgetForms c hc A q (example_3_73_forms c hc A q x) := by
  exact (congrArg (NativeOpenFlat.topCohomologyEquiv c hc A q)
    ((forms c hc A).forget_comparison (forms_resolution c hc A) q x)).trans
      (forget_compactFormComparison c hc A q _).symm

end ANNS.ChapterII.LocalDeRham
