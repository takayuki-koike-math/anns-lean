module

public import ANNS.ChapterIII.WeierstrassClosedBox

/-! # The finite union of valid boxes is a closed subcomplex -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000

open scoped Classical
open Set Topology Filter ANNS.SimplicialStars
namespace ANNS.ChapterIII.Triangulations.WeierstrassLift

open Metric

variable {k : ℕ} {R : Space k → Space k → Prop} {K : Set (Space k)}

theorem tracked_vertical (ih : Build (Base k)) (hk : IsCompact K)
    (h : ∀ x ∈ K, VerticalRule x R) :
    ∃ D : Set (Space k), K ⊆ D ∧
      ∃ ι : Type, ∃ T : Triangulation D ι, Tracked T Subtype.val ∧ ∀ {x y : D}, Shared T x y → R x.val y.val := by
  choose B hb using fun x : K => (h x.val x.property).closed_box
  obtain ⟨s,hs⟩ := hk.elim_finite_subcover (fun u => ball (B u).p (B u).r)
    (fun _ => isOpen_ball) (fun y hy => mem_iUnion.mpr ⟨⟨y,hy⟩,hb _⟩)
  let C (u : ↥s) := B u.val
  let _ : ∀ u, Finite (C u).J := fun u => (C u).finite
  let I := Σ u, (C u).J ⊕ Bool
  let W : I → Wall k := fun p => Sum.elim (C p.1).W
    (fun b => flatWall k ((C p.1).p.2 + if b then (C p.1).r else -(C p.1).r)) p.2
  let Q (u : ↥s) (y z : Base k) :=
    y ∈ closedBall (C u).p.1 (C u).r ↔ z ∈ closedBall (C u).p.1 (C u).r
  obtain ⟨V,hkv,κ,T,htr,ht⟩ := ih.walls hk
    (R := fun y z => ∀ i, Q i y z) (fun x => Rule.all (P := Q)
      (fun i => closed_ball_rule _ (C i).hr x)) W
  let U := ⋃ i, closedBall (C i).p (C i).r
  have ho : IsClosed U := isClosed_iUnion_of_finite fun _ => isClosed_closedBall
  have hU : K ⊆ U := by
    intro x hx
    obtain ⟨u,hu,hx'⟩ := mem_iUnion₂.mp (hs hx)
    exact mem_iUnion.mpr ⟨⟨u,hu⟩,ball_subset_closedBall hx'⟩
  have keep (i : ↥s) {x y : V} (hxy : Shared T x y)
      (hx : x.val ∈ closedBall (C i).p (C i).r) : y.val ∈ closedBall (C i).p (C i).r ∧ R x.val y.val := by
    refine (C i).controls (T := T) ?_ hxy hx
    intro a b e
    refine ⟨(ht e).1 i,fun j => (ht e).2 ⟨i,.inl j⟩,?_,(ht e).2 ⟨i,.inr true⟩⟩
    rw [sub_eq_add_neg]
    exact (ht e).2 ⟨i,.inr false⟩
  let j : ↥(V ∩ U) → V := Set.inclusion inter_subset_left
  have hj : IsEmbedding j := IsEmbedding.inclusion _
  have hm : OnFaces T (range j) := by
    have he : range j = (Subtype.val : V → Space k) ⁻¹' U := by
      ext x
      exact ⟨fun ⟨y,h⟩ => h ▸ y.property.2,fun h => ⟨⟨x.val,x.property,h⟩,rfl⟩⟩
    rw [he]
    refine ⟨ho.preimage continuous_subtypeVal,?_⟩
    intro x y hxy hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp (show x.val ∈ U from hx)
    exact mem_iUnion.mpr ⟨i,(keep i hxy hi).1⟩
  obtain ⟨S,hS,hS'⟩ := htr.restrict hj hm
  refine ⟨_,subset_inter hkv hU,κ,S,hS,?_⟩
  intro x y hxy
  obtain ⟨i,hi⟩ := mem_iUnion.mp x.property.2
  exact (keep i (hS' hxy) hi).2

end ANNS.ChapterIII.Triangulations.WeierstrassLift
