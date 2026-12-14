module

public import ANNS.ChapterI.GreeneRemovable

/-! # Connected exteriors in a neighbourhood of a compact set without holes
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


theorem NoHoles.local_connected [T2Space M] (hh : NoHoles K) (hk : IsClosed K)
    (hd : IsOpen D) (hl : IsCompact L) (hs : K ⊆ L) (ht : L ⊆ D)
    (hc : IsPreconnected (D \ L)) : IsPreconnected (D \ K) := by
  rw [isPreconnected_iff_subset_of_disjoint]
  intro A B ha hb h h0
  have aux (P Q : Set M) (hp : IsOpen P) (hq : IsOpen Q)
      (hu : D \ K ⊆ P ∪ Q) (he : (D \ K) ∩ (P ∩ Q) = ∅) (hp' : D \ L ⊆ P) :
      D \ K ⊆ P := by
    let W := (D \ K) ∩ Q
    have hdj : Disjoint W P := disjoint_left.mpr fun x hw hxp ↦
      notMem_empty x (he ▸ (show x ∈ (D \ K) ∩ (P ∩ Q) from ⟨hw.1,hxp,hw.2⟩))
    have hw : W ⊆ L := by
      intro x hx
      by_contra hn
      exact disjoint_left.mp hdj hx (hp' ⟨hx.1.1,hn⟩)
    have hx := closure_minimal hw hl.isClosed
    have hem : W = ∅ := by
      apply hh _ ((hd.sdiff hk).inter hq) (fun _ hy ↦ hy.1.2) _
        (hl.of_isClosed_subset isClosed_closure hx)
      intro x hy
      by_cases hkx : x ∈ K
      · exact Or.inr hkx
      have hz : x ∈ D \ K := ⟨ht (hx hy),hkx⟩
      refine Or.inl ⟨hz,(hu hz).resolve_left fun hxp ↦ ?_⟩
      obtain ⟨y,hy',hyw⟩ := mem_closure_iff.mp hy P hp hxp
      exact disjoint_left.mp hdj hyw hy'
    exact fun x hy ↦ (hu hy).resolve_right fun hq' ↦
      notMem_empty x (hem ▸ (show x ∈ W from ⟨hy,hq'⟩))
  have hsub : D \ L ⊆ D \ K := sdiff_subset_sdiff_right hs
  have hd' : (D \ L) ∩ (A ∩ B) = ∅ :=
    subset_empty_iff.mp ((inter_subset_inter_left _ hsub).trans h0.subset)
  rcases isPreconnected_iff_subset_of_disjoint.mp hc _ _ ha hb (hsub.trans h) hd' with h1|h1
  · exact Or.inl (aux A B ha hb h h0 h1)
  · exact Or.inr (aux B A hb ha (by rwa [union_comm]) (by rwa [inter_comm B]) h1)

end ANNS.GreeneWu
