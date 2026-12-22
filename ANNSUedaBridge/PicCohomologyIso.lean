module

public import ANNSUedaBridge.PicCohomologyInjective
public import ANNSUedaBridge.PicCohomologyAtlas

/-! # ANNS IV.6.9. The comparison with derived H¹, formula (304). -/

@[expose] public section
open Set Filter Function CategoryTheory
open scoped Topology Manifold ContDiff
open Ueda Ueda.Geometry Ueda.Formal TopologicalSpace
namespace ANNS.ChapterIV.SmoothCurve
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 4820
variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] {C : Set X} {p : X}


open ANNS.ChapterIV.GermCohomology
open ANNS.ChapterII OrderedCech OrderedCech.Comparison OrderedCech.Comparison.Trace
open AnalyticGerm
namespace AnalyticPicard
attribute [local instance] has_ext
namespace Atlas
variable {J : Type} {U : J → Opens X}
    (a : OrderedCech.Comparison.A (ambient X).sheaf U 1)

theorem realize_cycle (ha : d (ambient X).sheaf U 1 a = 0)
    (hu : C ⊆ (iSup U : Opens X)) (i j : J) (p : C) (hi : p.val ∈ U i) (hj : p.val ∈ U j) :
    (realize a ha hu).cycle.val i j p hi hj = (transition a i j).val ⟨p.val,hi,hj⟩ :=
  Additive.toMul.injective (scalar_germ _ (show p.val ∈ U i ⊓ U j from ⟨hi,hj⟩))

end Atlas

theorem toH_surjective [T2Space X] (hc : IsCompact C) : Surjective (toH C) := by
  intro x
  obtain ⟨I,T,c,hc'⟩ := Cycle.represents (P := along C) x.toAdd
  obtain ⟨J,_,U,hu,r,a,ha,he⟩ := (multiplicative C).lift hc c
  refine ⟨(Atlas.realize a ha hu).classOf,Multiplicative.toAdd.injective ?_⟩
  rw [toH_at,← hc']
  apply c.class_refine _ r
  intro i j p hi hj
  have hm : p ∈ tr (X := TopCat.of X) C (meet U ![i,j]) := by
    intro k
    fin_cases k
    · exact hi
    · exact hj
  exact (Atlas.realize_cycle a ha hu i j p hi hj).trans (he ![i,j] ⟨p,hm⟩)

/-- ANNS IV.6.9 (304). Holomorphic line bundles on shrinking neighborhoods of
a compact subset of a smooth surface. The codomain uses the derived H¹ of
locally represented *ambient* units. -/
def proposition_6_9 [T2Space X] (hc : IsCompact C) :
    Picard C ≃* Multiplicative (along C).HOne :=
  MulEquiv.ofBijective (toH C) ⟨toH_injective hc,toH_surjective hc⟩

theorem proposition_6_9_at [T2Space X] (hc : IsCompact C) (A : Atlas C) :
    (proposition_6_9 hc A.classOf).toAdd = A.cycle.cohomology := rfl

end AnalyticPicard

end
end ANNS.ChapterIV.SmoothCurve
