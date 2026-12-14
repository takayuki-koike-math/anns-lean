module

public import ANNS.ChapterI.CompactGermCorrection

/-! # Vanishing near a compact set from acyclicity on a neighbourhood basis

The primitive is constructed on a possibly smaller neighbourhood. No
finite good covering of the compact set is assumed. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
open Set Function TopologicalSpace

namespace ANNS.LinearOpenComplex

open LinearOpenPresheaf
universe u v

variable {M : Type u} [TopologicalSpace M]
    (K : ℕ → LinearOpenPresheaf.{u,v} M)
    (δ : ∀ q, Hom (K q) (K (q+1)))
    (hδ : ∀ q W x, (δ (q+1)).component W ((δ q).component W x)=0)
    (hK : ∀ q, (K q).Binary)
open Topology

def ExactBasis (S : Set M) : Prop :=
  ∀ x ∈ S, ∀ W : Opens M, x ∈ W → ∃ U : Opens M, x ∈ U ∧ U ≤ W ∧
    ∀ p (z : (K p).obj U), (δ p).component U z=0 → HasPrimitive K δ p U z

def ExactNear (p : ℕ) (S : Set M) (W : Opens M) (z : (K p).obj W) : Prop :=
  ∃ U : Opens M, ∃ h : U ≤ W, S ⊆ U ∧ HasPrimitive K δ p U ((K p).restriction U W h z)

theorem primitive_zero_iff (U : Opens M) (z : (K 0).obj U) :
    HasPrimitive K δ 0 U z ↔ z=0 := by
  constructor
  · rintro ⟨y,rfl⟩
    rfl
  · rintro rfl
    exact ⟨0,map_zero _⟩

include hK in
theorem exactNear_zero_union {S T : Set M} (W : Opens M) (z : (K 0).obj W)
    (hS : ExactNear K δ 0 S W z) (hT : ExactNear K δ 0 T W z) :
    ExactNear K δ 0 (S ∪ T) W z := by
  obtain ⟨U,hu,hs,hx⟩ := hS
  obtain ⟨V,hv,ht,hy⟩ := hT
  refine ⟨U ⊔ V,sup_le hu hv,union_subset_union hs ht,(primitive_zero_iff K δ _ _).mpr ?_⟩
  apply (hK 0).sep
  · rw [(K 0).restriction_comp,map_zero]
    exact (primitive_zero_iff K δ _ _).mp hx
  · rw [(K 0).restriction_comp,map_zero]
    exact (primitive_zero_iff K δ _ _).mp hy

variable [T2Space M]

include hK hδ in
theorem exactNear_succ_union (p : ℕ) {S T : Set M} (hS : IsCompact S) (hT : IsCompact T)
    (ih : ∀ U : Opens M, S ∩ T ⊆ U → ∀ x : (K p).obj U, (δ p).component U x=0 →
      ExactNear K δ p (S ∩ T) U x)
    (W : Opens M) (z : (K (p+1)).obj W)
    (ha : ExactNear K δ (p+1) S W z) (hb : ExactNear K δ (p+1) T W z) :
    ExactNear K δ (p+1) (S ∪ T) W z := by
  obtain ⟨U,hu,hs,a,hx⟩ := ha
  obtain ⟨V,hv,ht,b,hy⟩ := hb
  obtain ⟨R,hr,hR,hy'⟩ := ih (U ⊓ V) (inter_subset_inter hs ht) _
    (difference_closed K δ p hu hv z a b hx hy)
  obtain ⟨U',V',hs',ht',hu',hv',hsmall⟩ :=
    CompactNeighborhoodInduction.shrink_overlap hS hT U V R hs ht hR
  exact ⟨U' ⊔ V',sup_le (hu'.trans hu) (hv'.trans hv),union_subset_union hs' ht',
    primitive_union_shrink K δ hδ hK p hu hv hu' hv' hr hsmall z a b hx hy hy'⟩

variable [LocallyCompactSpace M]

include hK hδ in
theorem exactNear_compact (p : ℕ) (S : Set M) (hc : IsCompact S) (hb : ExactBasis K δ S)
    (W : Opens M) (hw : S ⊆ W) (z : (K p).obj W) (hz : (δ p).component W z=0) :
    ExactNear K δ p S W z := by
  induction p using Nat.strong_induction_on generalizing S W with
  | ind p ih =>
    let P : Set M → Prop := fun s ↦ ∃ L : Set M, IsCompact L ∧ s ⊆ L ∧ L ⊆ S ∧ ExactNear K δ p L W z
    suffices H : P S by
      obtain ⟨L,_,hs,_,U,hu,hl,h⟩ := H
      exact ⟨U,hu,hs.trans hl,h⟩
    apply hc.induction_on (p := P)
    · let := (hK p).empty
      exact ⟨∅,isCompact_empty,Subset.rfl,empty_subset _,⊥,bot_le,empty_subset _,0,Subsingleton.elim _ _⟩
    · rintro s t hst ⟨L,hl,ht,h⟩
      exact ⟨L,hl,hst.trans ht,h⟩
    · rintro s t ⟨L,hl,hs,hls,ha⟩ ⟨N,hn,ht,hns,hb'⟩
      refine ⟨L ∪ N,hl.union hn,union_subset_union hs ht,union_subset hls hns,?_⟩
      cases p with
      | zero => exact exactNear_zero_union K δ hK W z ha hb'
      | succ p =>
        apply exactNear_succ_union K δ hδ hK p hl hn _ W z ha hb'
        intro U hu x hx
        exact ih p (Nat.lt_succ_self p) (L ∩ N) (hl.inter_right hn.isClosed)
          (fun y hy ↦ hb y (hls hy.1)) U hu x hx
    · intro x hx
      obtain ⟨U,hxU,hUW,hU⟩ := hb x hx W (hw hx)
      obtain ⟨L,hl,hxL,hLU⟩ := exists_compact_between isCompact_singleton U.isOpen
        (singleton_subset_iff.mpr hxU)
      refine ⟨interior L ∩ S,by rw [inter_comm]; exact inter_mem_nhdsWithin S (isOpen_interior.mem_nhds (hxL (mem_singleton x))),
        L ∩ S,hl.inter_right hc.isClosed,inter_subset_inter interior_subset (Subset.refl _),inter_subset_right,
        U,hUW,inter_subset_left.trans hLU,hU p _ ?_⟩
      rw [(δ p).natural,hz,map_zero]

end ANNS.LinearOpenComplex
