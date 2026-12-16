module

public import ANNS.ChapterII.LocalDRFrame
public import ANNS.ChapterII.TopologicalComparisonParallel

/-! # ANNS II.3.65, II.3.73. Agreement with the existing sheaf of parallel sections of II.3.83. -/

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

open OrderedCech OrderedCech.Parallel

def parallelSections (U : Opens M) :
    Sec (Coeff M) (flatSheaf c hc A) U ≃+ sectionGroup c hc A U :=
  (forms c hc A).sectionsEquiv U

theorem parallelSections_res {V U : Opens M} (i : V ≤ U)
    (s : Sec (Coeff M) (flatSheaf c hc A) U) :
    parallelSections c hc A V ((flatSheaf c hc A).val.map (homOfLE i).op s) =
    restriction c hc A i (parallelSections c hc A U s) :=
  Subtype.ext ((forms c hc A).value_res i s)

def parallelPresheaf :
    (flatSheaf c hc A).val.presheaf ≅ OrderedCech.Parallel.presheaf c hc A := by
  let e (U : (Opens M)ᵒᵖ) :
      (flatSheaf c hc A).val.presheaf.obj U ≅ (OrderedCech.Parallel.presheaf c hc A).obj U :=
    { hom := AddCommGrpCat.ofHom (parallelSections c hc A U.unop).toAddMonoidHom
      inv := AddCommGrpCat.ofHom (parallelSections c hc A U.unop).symm.toAddMonoidHom
      hom_inv_id := ConcreteCategory.hom_ext _ _ (parallelSections c hc A U.unop).symm_apply_apply
      inv_hom_id := ConcreteCategory.hom_ext _ _ (parallelSections c hc A U.unop).apply_symm_apply }
  exact NatIso.ofComponents e fun i ↦ ConcreteCategory.hom_ext _ _
    (parallelSections_res c hc A i.unop.le)

def parallelIso :
    (SheafOfModules.toSheaf (Coeff M)).obj (flatSheaf c hc A) ≅ OrderedCech.Parallel.sheaf c hc A where
  hom := ⟨(parallelPresheaf c hc A).hom⟩
  inv := ⟨(parallelPresheaf c hc A).inv⟩
  hom_inv_id := by ext1; exact (parallelPresheaf c hc A).hom_inv_id
  inv_hom_id := by ext1; exact (parallelPresheaf c hc A).inv_hom_id

end ANNS.ChapterII.LocalDeRham
