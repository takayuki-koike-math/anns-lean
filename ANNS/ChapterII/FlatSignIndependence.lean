module

public import ANNS.ChapterII.FlatSignGood
public import ANNS.ChapterII.GoodParallelGeneral

/-! # ANNS II.3.65, II.3.83 and A.1.5. Independence of the triangulation. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.LocalDeRham.Descent

open FunctionRegularity SheafModules BundleConnection.Primal
open scoped ContDiff Manifold
variable {E J B : Type} {M : TopCat.{0}} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [T2Space M] [SigmaCompactSpace M]
    [Group B] [TopologicalSpace B] {r : ℕ}
    [DistribMulAction B (Fin r → ℂ)] [SMulCommClass B ℂ (Fin r → ℂ)]
    [ContinuousSMul B (Fin r → ℂ)] (c : CousinData.Cocycle J M B) (hc : c.IsFlat)
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin r → ℂ) (c.NativeFiber (F := Fin r → ℂ) hc))

open OrderedCech.Comparison NativeCechForms NativeCechFlat
attribute [local instance] ANNS.ChapterII.sections_additive OrderedCech.has_ext
variable {ι : Type} (U : ι → Opens M)

open OrderedCech OrderedCech.TopologicalComparison ANNS.SimplicialStars
variable {κ : Type} (T : Triangulation M κ)

theorem triangulated (q : ℕ) (x : FlatPrimalDeRham.Cohomology c hc A q) :
    Parallel.example_3_83 c hc A T q x = (example_3_83 c hc A q).symm x :=
  example_3_83_good_inverse c hc A (stars T) (stars_cover T)
    (stars_good T).contractible_meet q x

theorem triangulated_cech (q : ℕ) (x : FlatPrimalDeRham.Cohomology c hc A q) :
    Parallel.example_3_83_cech c hc A T q x = (example_3_83_cech c hc A q).symm x := by
  apply (example_3_83_cech c hc A q).injective
  rw [example_3_83_compare, Parallel.example_3_83_compare, triangulated,
    AddEquiv.apply_symm_apply,AddEquiv.apply_symm_apply]

/-- Both the derived comparison and the class in global Čech cohomology
are independent of all triangulation data. -/
theorem independent {κ' : Type} (S : Triangulation M κ') (q : ℕ) :
    Parallel.example_3_83 c hc A T q = Parallel.example_3_83 c hc A S q ∧
    Parallel.example_3_83_cech c hc A T q = Parallel.example_3_83_cech c hc A S q := by
  constructor
  · exact AddEquiv.ext (fun x ↦ (triangulated c hc A T q x).trans
      (triangulated c hc A S q x).symm)
  · exact AddEquiv.ext (fun x ↦ (triangulated_cech c hc A T q x).trans
      (triangulated_cech c hc A S q x).symm)

end ANNS.ChapterII.LocalDeRham.Descent
