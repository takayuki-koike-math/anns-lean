module

public import ANNS.ChapterI.GreeneLabels

/-! # Shrinking open sets to finitely many disjoint compact continua
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Topology Bundle TopologicalSpace MeasureTheory
open scoped ContDiff Manifold

namespace ANNS.GreeneWu
open EllipticLocal CoordinatePDE

open Metric
variable {M : Type*} [TopologicalSpace M] {K L U V D : Set M}


structure Pieces (K U : Set M) (S : Set (Set M)) : Prop where
  finite : S.Finite
  good : ∀ L ∈ S,IsCompact L ∧ IsConnected L ∧ L ⊆ U
  cover : K ⊆ ⋃₀ S
  disjoint : ∀ L ∈ S,∀ D ∈ S, L = D ∨ Disjoint L D

variable [T2Space M] [LocallyCompactSpace M] [LocallyConnectedSpace M]

theorem compact_pieces (hk : IsCompact K) (hu : IsOpen U) (hs : K ⊆ U) :
    ∃ S : Set (Set M),Pieces K U S := by
  classical
  obtain ⟨L,hl,ht,h⟩ := exists_compact_between hk hu hs
  let V := connectedComponentIn (interior L)
  obtain ⟨s,hc⟩ := hk.elim_finite_subcover V (fun _ ↦ isOpen_interior.connectedComponentIn)
    (fun x hx ↦ mem_iUnion.mpr ⟨x,mem_connectedComponentIn (ht hx)⟩)
  let T := (s : Set M) ∩ L
  let W := connectedComponentIn L
  refine ⟨W '' T,⟨(s.finite_toSet.inter_of_left L).image W,?_,?_,?_⟩⟩
  · rintro _ ⟨x,hx,rfl⟩
    have he : x ∈ W x := mem_connectedComponentIn hx.2
    have hm : W x ⊆ L := connectedComponentIn_subset _ _
    have hh : IsPreconnected (W x) := isPreconnected_connectedComponentIn
    have hh' : IsClosed (W x) := isClosed_of_closure_subset
      (hh.closure.subset_connectedComponentIn (subset_closure he) (closure_minimal hm hl.isClosed))
    exact ⟨hl.of_isClosed_subset hh' hm,⟨⟨_,he⟩,hh⟩,hm.trans h⟩
  · intro x hx
    obtain ⟨y,hy,hxy⟩ := mem_iUnion₂.mp (hc hx)
    have hxy' : x ∈ W y := connectedComponentIn_mono _ interior_subset hxy
    have hy' : y ∈ L := by
      by_contra hn
      simp only [W,connectedComponentIn_eq_empty hn,notMem_empty] at hxy'
    exact mem_sUnion.mpr ⟨_,⟨y,⟨hy,hy'⟩,rfl⟩,hxy'⟩
  · rintro _ ⟨x,_,rfl⟩ _ ⟨y,_,rfl⟩
    by_cases hd : Disjoint (W x) (W y)
    · exact Or.inr hd
    obtain ⟨z,hz,hz'⟩ := not_disjoint_iff.mp hd
    exact Or.inl ((connectedComponentIn_eq hz).trans (connectedComponentIn_eq hz').symm)

end ANNS.GreeneWu
