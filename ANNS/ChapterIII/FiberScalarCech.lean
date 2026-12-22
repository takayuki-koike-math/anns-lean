module

public import ANNS.ChapterIII.FiberScalarSections
public import ANNS.ChapterIII.FiberCechInjection

/-! # ANNS III.2.206–209. Čech cochains of the structure sheaf on a family of open sets -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2340000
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

abbrev ab := Bumping.underlying (X := OkaSpace.analytic S) (unitSheaf L)
abbrev cochains (U : I → Opens Y) (q : ℕ) := A (ab L S) U q
abbrev differential (U : I → Opens Y) (q : ℕ) := d (ab L S) U q
abbrev component (s : cochains L S U 0) (i : I) : O L S (U i) :=
  point (ab L S).obj U s i le_rfl
abbrev double (t : cochains L S U 1) (i j : I) : O L S (U i ⊓ U j) :=
  edge (ab L S).obj U t i j inf_le_left inf_le_right

def vertices (f : ∀ i, O L S (U i)) : cochains L S U 0 :=
  CechOne.vertices (ab L S) U f

def edges (f : ∀ i j, O L S (U i ⊓ U j)) : cochains L S U 1 :=
  CechOne.pairs (ab L S) U f

theorem vertices_apply (f : ∀ i, O L S (U i)) (i : I) :
    component L S (vertices L S (U := U) f) i = f i := by
  unfold component vertices
  rw [CechOne.vertices_apply,res_id]

theorem edges_apply (f : ∀ i j, O L S (U i ⊓ U j)) (i j : I) :
    double L S (edges L S (U := U) f) i j = f i j := by
  unfold double edges
  rw [CechOne.pairs_apply,res_id]

theorem ext_one {t s : cochains L S U 1}
    (h : ∀ i j (x : ↥(U i ⊓ U j)),
      value L S (double L S t i j) x = value L S (double L S s i j) x) : t = s :=
  CechOne.ext (fun i j => Scalar.ext L S (h i j))

theorem delta_values (v : cochains L S U 0) (i j : I) (x : ↥(U i ⊓ U j)) :
    value L S (double L S (differential L S U 0 v) i j) x =
      value L S (component L S v j) ⟨x.val,x.property.2⟩ -
      value L S (component L S v i) ⟨x.val,x.property.1⟩ := by
  unfold double differential d
  rw [delta_zero]
  rfl

theorem edge_values (t : cochains L S U 1)
    (hi : W ≤ U i) (hj : W ≤ U j) (x : W) :
    value L S (edge (ab L S).obj U t i j hi hj) x =
      value L S (double L S t i j) ⟨x.val,hi x.property,hj x.property⟩ := rfl

theorem closed (t : cochains L S U 1)
    (h : ∀ i j k (x : Y) (hi : x ∈ U i) (hj : x ∈ U j) (hk : x ∈ U k),
      value L S (double L S t j k) ⟨x,hj,hk⟩ - value L S (double L S t i k) ⟨x,hi,hk⟩ +
        value L S (double L S t i j) ⟨x,hi,hj⟩ = 0) : differential L S U 1 t = 0 := by
  apply (CechOne.closed_iff _).mpr
  intro i j k W hi hj hk
  apply Scalar.ext L S (W := W)
  exact fun x => h i j k x.val (hi x.property) (hj x.property) (hk x.property)

end ANNS.ChapterIII.FiberExpansion.Scalar
