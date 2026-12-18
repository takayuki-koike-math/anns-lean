module

public import ANNS.ChapterIII.IrreducibleClosedSpace

/-! # ANNS III.2.48. The local dimension is the maximum of the dimensions of the global components through the point -/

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
open Coherence ANNS.ChapterII.SheafModules

variable {R T : LocRingSpC} {x : R.space} {U V W : Opens R.space} {n m k : ℕ}

namespace AnalyticGeometry

open QuotientCoherence (germAt germAt_res)

variable {A B : Set R.space} {D : Opens (H n)}

open LocalCoordinates

namespace Dimension

open Branches
open scoped ENat

open Components
variable {p q : R.space}

def componentDim (R : LocRingSpC) (i : pieces R) := dim (vanishing R (family R i)).object

theorem component_dim (h : IsComplexSpace R) {i : pieces R} (hp : p ∈ family R i) :
    componentDim R i = ofGerm R p (setGerm R p (family R i)) := by
  obtain ⟨_,ha,hi⟩ := family_properties h i
  obtain ⟨n,hn⟩ := hi.pure h ha
  let y : (vanishing R (family R i)).base := ⟨p,(support_vanishing ha).ge hp⟩
  exact hn.dim_eq.trans ((hn.2 y).symm.trans (closed_germ _ y))

theorem dim_at_regular (h : IsComplexSpace R) {i : pieces R} (hp : p ∈ i.val) :
    componentDim R i = localDim R p := by
  have hm := (piece_properties h i).1.eventually_mem hp
  have he : setGerm R p (family R i) = ⊤ := by
    apply top_unique
    exact (set_le (A := univ)).mpr (hm.mono fun _ hy _ ↦ subset_closure hy)
  rw [component_dim h (i := i) (p := p) (subset_closure hp),he,germ_top_dim h]

theorem maximum_components (h : IsComplexSpace R) (p : R.space) :
    {i | p ∈ family R i}.Finite ∧
    IsGreatest (componentDim R '' {i | p ∈ family R i}) (localDim R p) := by
  refine ⟨(family_finite h).point_finite p,?_,?_⟩
  · obtain ⟨y,_,hr,hd,hp⟩ := realized h p univ_mem
    let i : pieces R := ⟨part R y,y,hr,rfl⟩
    exact ⟨i,hp,(dim_at_regular h (i := i) (mem_part hr)).trans hd⟩
  rintro _ ⟨i,hi,rfl⟩
  rw [component_dim h (i := i) (p := p) hi]
  exact ((germ_mono p) le_top).trans_eq (germ_top_dim h p)

end Dimension

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
