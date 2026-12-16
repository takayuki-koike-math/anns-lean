module

public import ANNS.ChapterII.LocalScalarsSubring
public import ANNS.ChapterII.LocalDRForgetForms

/-! # ANNS II.3.65–66, II.3.73. The true derived groups over every coefficient subring still compute de Rham cohomology. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.LocalDeRham.SubringCoeffs

open FunctionRegularity SheafModules BundleConnection.Primal
open scoped ContDiff Manifold
variable {E J B : Type} {M : TopCat.{0}} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [T2Space M] [SigmaCompactSpace M]
    [Group B] [TopologicalSpace B] {r : ℕ}
    [DistribMulAction B (Fin r → ℂ)] [SMulCommClass B ℂ (Fin r → ℂ)]
    [ContinuousSMul B (Fin r → ℂ)] (c : CousinData.Cocycle J M B) (hc : c.IsFlat)
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin r → ℂ) (c.NativeFiber (F := Fin r → ℂ) hc))
variable (T : Subring ℂ)

def ordinaryForms (q : ℕ) :
    (sheafCohomology M (localValues M T).sheaf ⊤ q).obj (restricted T (flatSheaf c hc A)) ≃+
      FlatPrimalDeRham.Cohomology c hc A q :=
  (ordinary T (flatSheaf c hc A) q).symm.trans (example_3_65_forms c hc A q).toAddEquiv

def compactForms (q : ℕ) :
    (compactCohomology (localValues M T).sheaf q).obj (restricted T (flatSheaf c hc A)) ≃+
      CompactDeRham c hc A q :=
  (compact T (flatSheaf c hc A) q).symm.trans (example_3_73_forms c hc A q).toAddEquiv

theorem forget_forms (q : ℕ) (x :
    (compactCohomology (localValues M T).sheaf q).obj (restricted T (flatSheaf c hc A))) :
    ordinaryForms c hc A T q ((discardH (localValues M T).sheaf (Supports.compact M) q).app
        (restricted T (flatSheaf c hc A)) x) =
      forgetForms c hc A q (compactForms c hc A T q x) := by
  obtain ⟨z,rfl⟩ := (compact T (flatSheaf c hc A) q).surjective x
  rw [← discard,ordinaryForms,compactForms,AddEquiv.trans_apply,AddEquiv.trans_apply,
    AddEquiv.symm_apply_apply,AddEquiv.symm_apply_apply]
  exact LocalDeRham.forget_forms c hc A q z

end ANNS.ChapterII.LocalDeRham.SubringCoeffs
