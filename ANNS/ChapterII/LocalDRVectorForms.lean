module

public import ANNS.ChapterII.LocalDRVectorComparison
public import ANNS.ChapterII.LocalDRForgetForms

/-! # ANNS II.3.65, II.3.73. De Rham cohomology from derived sections of the actual sheaf of complex vector spaces. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.LocalDeRham.Vector

open FunctionRegularity SheafModules BundleConnection.Primal
open scoped ContDiff Manifold
variable {E J B : Type} {M : TopCat.{0}} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [T2Space M] [SigmaCompactSpace M]
    [Group B] [TopologicalSpace B] {r : ℕ}
    [DistribMulAction B (Fin r → ℂ)] [SMulCommClass B ℂ (Fin r → ℂ)]
    [ContinuousSMul B (Fin r → ℂ)] (c : CousinData.Cocycle J M B) (hc : c.IsFlat)
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin r → ℂ) (c.NativeFiber (F := Fin r → ℂ) hc))

def ordinaryForms (q : ℕ) :
    (ordinaryGroup M q).obj (sheaf M (flatSheaf c hc A)) ≃ₗ[ℂ]
      FlatPrimalDeRham.Cohomology c hc A q :=
  ((ordinary M q).app (flatSheaf c hc A)).toLinearEquiv.symm.trans (example_3_65_forms c hc A q)

theorem ordinary_forms (q : ℕ) (x : (H M q).obj (flatSheaf c hc A)) :
    ordinaryForms c hc A q ((ordinary M q).hom.app (flatSheaf c hc A) x) = example_3_65_forms c hc A q x :=
  congrArg (example_3_65_forms c hc A q)
    (((ordinary M q).app (flatSheaf c hc A)).toLinearEquiv.symm_apply_apply x)

def compactForms (q : ℕ) :
    (compactGroup M q).obj (sheaf M (flatSheaf c hc A)) ≃ₗ[ℂ]
      CompactDeRham c hc A q :=
  ((compact M q).app (flatSheaf c hc A)).toLinearEquiv.symm.trans (example_3_73_forms c hc A q)

theorem compact_forms (q : ℕ) (x : (Hc M q).obj (flatSheaf c hc A)) :
    compactForms c hc A q ((compact M q).hom.app (flatSheaf c hc A) x) = example_3_73_forms c hc A q x :=
  congrArg (example_3_73_forms c hc A q)
    (((compact M q).app (flatSheaf c hc A)).toLinearEquiv.symm_apply_apply x)

theorem forget_forms (q : ℕ) (x : (compactGroup M q).obj (sheaf M (flatSheaf c hc A))) :
    ordinaryForms c hc A q ((forget M q).app _ x) =
      forgetForms c hc A q (compactForms c hc A q x) := by
  obtain ⟨y,rfl⟩ := ((compact M q).app (flatSheaf c hc A)).toLinearEquiv.surjective x
  have h := ConcreteCategory.congr_hom (natural M q (flatSheaf c hc A)) y
  exact (congrArg (ordinaryForms c hc A q) h.symm).trans
    ((ordinary_forms c hc A q _).trans ((LocalDeRham.forget_forms c hc A q y).trans
      (congrArg (forgetForms c hc A q) (compact_forms c hc A q y)).symm))

end ANNS.ChapterII.LocalDeRham.Vector
