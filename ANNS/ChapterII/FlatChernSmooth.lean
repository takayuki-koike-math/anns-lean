module

public import ANNS.ChapterII.FlatChernSingular
public import ANNS.ChapterII.FlatChernCriterion
public import ANNS.ChapterII.FlatChernLocally
public import ANNS.ChapterII.SingularEdgeManifold
public import ANNS.ChapterII.ContinuousAtlasForget

/-! # ANNS II.3.86–88. Smooth classification by integral singular cohomology and smooth triviality for the mini-exercise. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.ContinuousAtlas

open ANNS.AlgebraicTopology CousinData
open OrderedCech OrderedCech.Comparison OrderedCech.TopologicalComparison
open scoped ContDiff Manifold
attribute [local instance] OrderedCech.has_ext
namespace Smooth
variable (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] {X : TopCat.{0}}
    [ChartedSpace E X] [IsManifold 𝓘(ℝ,E) ∞ X]

def fromFlat (P : CousinData.Flat.Presented X ℂˣ ℂ) : Presented E X := by
  refine ⟨P.space,?_⟩
  intro i j x
  apply contMDiffAt_const.congr_of_eventuallyEq
  exact ((P.flat i j).comp (fun a ↦ a.val)).eventually_eq x

variable [FiniteDimensional ℝ E] [T2Space X] [SigmaCompactSpace X]

def example_3_87_singular (X : TopCat.{0}) [ChartedSpace E X] [IsManifold 𝓘(ℝ,E) ∞ X]
    [T2Space X] [SigmaCompactSpace X] :
    Classes E X ≃+ LineClass.IntegralH2 X :=
  let : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace E X
  (smoothChern E X).trans (SingularEdge.sheaf (SingularEdge.lc_of_charted E X) ℤ 2)

theorem singular_forget [ParacompactSpace X] (L : Classes E X) :
    singularClass X (forgetAddEquiv E X L) = example_3_87_singular E X L :=
  congrArg (SingularEdge.sheafMap X ℤ 2) (smoothChern_forget L)

theorem singular_apply [ParacompactSpace X] (P : Presented E X) :
    example_3_87_singular E X (smoothBundleClass P) = singularChern P.val.atlas.cocycle := by
  rw [← singular_forget,forgetAddEquiv_apply,singularClass_apply]

theorem singular_zero (P : Presented E X) :
    example_3_87_singular E X (smoothBundleClass P) = 0 ↔ Isomorphic P (product E X) := by
  rw [← smoothChern_zero_iff_product,AddEquiv.map_eq_zero_iff,AddEquiv.map_eq_zero_iff]

theorem admits_flat [ParacompactSpace X] (P : Presented E X) :
    (∃ F : CousinData.Flat.Presented X ℂˣ ℂ, Isomorphic P (fromFlat E F)) ↔
      Sheaf.H.map (coefficient X (fromInteger ℂ 1)) 2 (smoothChern E X (smoothBundleClass P)) = 0 := by
  rw [← smoothChern_forget,forgetAddEquiv_apply]
  exact (exists_congr fun F ↦ isomorphic_iff P (fromFlat E F)).trans (flat_presentation_iff P.val)

theorem mini_exercise_3_88_smooth
    [Module.Finite ℤ (IntegralSingularHomology X 1)]
    [Module.IsTorsionFree ℤ (IntegralSingularHomology X 1)] (P : CousinData.Flat.Presented X ℂˣ ℂ) :
    Isomorphic (fromFlat E P) (product E X) := by
  let : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace E X
  exact (isomorphic_iff _ _).mpr (mini_exercise_3_88_ii_lc (SingularEdge.lc_of_charted E X) P)

end Smooth

end ANNS.ChapterII.ContinuousAtlas
