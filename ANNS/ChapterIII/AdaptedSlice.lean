module

public import ANNS.ChapterIII.SliceCoordinates

/-! # ANNS III.2.7. Centered charts cutting out a submanifold -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {n m k : ℕ}

open Atlas
namespace Slice

variable {A : Atlas X} {B : Atlas Y} {S : Set X} {p q : S} {r s : ℕ}

/-- `m` is the number of free coordinates and `r` the number of equations. -/
structure Frame (A : Atlas X) {S : Set X} (p : S) (m r : ℕ) where
  e : OpenPartialHomeomorph X (H (m+r))
  admitted : A.Admits ⟨m+r,e⟩
  mem : p.val ∈ e.source
  zero : e p.val = 0
  locus : ∀ x ∈ e.source, x ∈ S ↔ last m r (e x) = 0

namespace Frame

variable (a : Frame A p m r) {v : H m} {u : S}

theorem formula_141 :
    a.e '' (S ∩ a.e.source) = {z ∈ a.e.target | ∀ i : Fin r, z (Fin.natAdd m i) = 0} := by
  ext z
  constructor
  · rintro ⟨x,⟨hx,hs⟩,rfl⟩
    exact ⟨a.e.map_source hs,fun i ↦ congrFun ((a.locus x hs).mp hx) i⟩
  · rintro ⟨hz,hv⟩
    refine ⟨a.e.symm z,⟨?_,a.e.map_target hz⟩,a.e.right_inv hz⟩
    rw [a.locus _ (a.e.map_target hz),a.e.right_inv hz]
    exact funext hv

include a in
theorem dimension : A.dim p.val = m+r := Atlas.dim_eq a.admitted a.mem

def src : Set S := Subtype.val ⁻¹' a.e.source

def tgt : Set (H m) := incl m r ⁻¹' a.e.target

theorem coord_eq (hu : u ∈ a.src) : incl m r (first m r (a.e u.val)) = a.e u.val :=
  incl_first ((a.locus _ hu).mp u.property)

theorem into (hu : u ∈ a.src) : first m r (a.e u.val) ∈ a.tgt := by
  change incl m r _ ∈ a.e.target
  rw [a.coord_eq hu]
  exact a.e.map_source hu

theorem param_mem (hv : v ∈ a.tgt) : a.e.symm (incl m r v) ∈ S := by
  rw [a.locus _ (a.e.map_target hv),a.e.right_inv hv,last_incl]

def param (v : H m) : S :=
  if hv : v ∈ a.tgt then ⟨a.e.symm (incl m r v),a.param_mem hv⟩ else p

theorem param_val (hv : v ∈ a.tgt) : (a.param v).val = a.e.symm (incl m r v) := by
  simp only [param,dite_eq_left hv]

theorem back (hv : v ∈ a.tgt) : a.param v ∈ a.src := by
  change (a.param v).val ∈ a.e.source
  rw [a.param_val hv]
  exact a.e.map_target hv

theorem insert_param (hv : v ∈ a.tgt) : a.e (a.param v).val = incl m r v := by
  rw [a.param_val hv,a.e.right_inv hv]

end Frame

end Slice

end ANNS.ChapterIII.ComplexGeometry
