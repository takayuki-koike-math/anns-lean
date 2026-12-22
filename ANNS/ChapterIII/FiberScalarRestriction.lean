module

public import ANNS.ChapterIII.FiberScalarCech

/-! # ANNS III.2.206–209. Pointwise triple relations and restriction of scalar edges -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2370000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.FiberExpansion.Scalar

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6000
open Set Function Filter Topology ComplexGeometry ComplexGeometry.AnalyticGeometry
open ANNS.ChapterII.Ringed ANNS.ChapterIII.SectionTopology ANNS.ChapterIII.Bumping
open scoped ANNS.ChapterIII.SectionTopology Topology
variable {Y : Type} [TopologicalSpace Y] (L : ComplexGeometry.Atlas Y)
variable (S : IsComplexSpace L.object)
open ANNS.ChapterII OrderedCech OrderedCech.Comparison
attribute [local instance] OrderedCech.has_ext
variable {I J : Type} {U : I → Opens Y} {V : J → Opens Y}
variable {W Z : Opens Y} {x : Y} {i j k : I}

theorem triple {t : cochains L S U 1} (h : differential L S U 1 t = 0)
    (i j k : I) (x : Y) (hi : x ∈ U i) (hj : x ∈ U j) (hk : x ∈ U k) :
    value L S (double L S t j k) ⟨x,hj,hk⟩ - value L S (double L S t i k) ⟨x,hi,hk⟩ +
      value L S (double L S t i j) ⟨x,hi,hj⟩ = 0 := by
  let W := U i ⊓ U j ⊓ U k
  have e := (CechOne.closed_iff t).mp h i j k W
    (inf_le_left.trans inf_le_left) (inf_le_left.trans inf_le_right) inf_le_right
  exact congrArg (fun f : O L S W => value L S f ⟨x,⟨hi,hj⟩,hk⟩) e

theorem pull_values (r : OrderedCech.Refinement (X := TopCat.of Y) U V)
    (t : cochains L S U 1) (i j : J) (x : ↥(V i ⊓ V j)) :
    value L S (double L S (pull (ab L S).obj r 1 t) i j) x =
      value L S (double L S t (r.index i) (r.index j))
        ⟨x.val,r.le i x.property.1,r.le j x.property.2⟩ := by
  let W := V i ⊓ V j
  let hi : W ≤ U (r.index i) := inf_le_left.trans (r.le i)
  let hj : W ≤ U (r.index j) := inf_le_right.trans (r.le j)
  refine Eq.trans ?_ (edge_values L S t hi hj x)
  apply congrArg (fun f : O L S W => value L S f x)
  unfold double edge part
  change res (ab L S).obj _ (res (ab L S).obj (refine_le r ![i,j]) (t _)) = _
  rw [res_res]
  exact part_congr _ _ t (by funext l;fin_cases l <;> rfl)

end ANNS.ChapterIII.FiberExpansion.Scalar
