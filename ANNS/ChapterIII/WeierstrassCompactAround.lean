module

public import ANNS.ChapterIII.WeierstrassCompactAtlas

/-! # One compatible triangulation around an arbitrary compact set -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000

open scoped Classical
open Set Topology Filter ANNS.SimplicialStars
namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry
open Triangulations Underlying ComplexTangent CWBridge WeierstrassLift

variable {X I : Type} [TopologicalSpace X] {C : X → Chart X} {n : ℕ}
    {S : I → Set X} {K O : Set X}

theorem semianalytic_union [Finite I] (hs : ∀ i, Semianalytic C (S i)) :
    Semianalytic C (⋃ i, S i) := by
  apply semianalytic_detected hs (locallyFinite_of_finite S)
  intro y z e
  simp only [mem_iUnion]
  exact exists_congr e

theorem semianalytic_sdiff {A B : Set X} (ha : Semianalytic C A) (hb : Semianalytic C B) :
    Semianalytic C (A \ B) := by
  let F : Bool → Set X := fun b => if b then A else B
  have hf : ∀ i, Semianalytic C (F i) := by
    rintro (_ | _)
    · exact hb
    exact ha
  exact semianalytic_detected hf (locallyFinite_of_finite F)
    (fun _ _ e => and_congr (e true) (not_congr (e false)))

variable [T2Space X]

theorem compact_ball_union (ha : RealAtlas C n) (hk : IsCompact K)
    (ho : IsOpen O) (hko : K ⊆ O) :
    ∃ U : Set X, IsOpen U ∧ K ⊆ U ∧ closure U ⊆ O ∧ IsCompact (closure U) ∧
      Semianalytic C U ∧ Semianalytic C (closure U) := by
  choose B hb hc hs hm using fun x : K =>
    coordinate_ball_at ha x.val (ho.mem_nhds (hko x.property))
  obtain ⟨s,h⟩ := hk.elim_finite_subcover (fun x => (B x : Set X)) (fun x => (B x).isOpen)
    (fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,hb _⟩)
  let U (j : ↥s) := (B j.val : Set X)
  refine ⟨⋃ j, U j,isOpen_iUnion (fun j => (B j.val).isOpen),?_,?_⟩
  · intro x hx
    obtain ⟨j,hj,hx'⟩ := mem_iUnion₂.mp (h hx)
    exact mem_iUnion.mpr ⟨⟨j,hj⟩,hx'⟩
  rw [closure_iUnion_of_finite]
  exact ⟨iUnion_subset (fun j => hs j.val),isCompact_iUnion (fun j => hc j.val),
    semianalytic_union (fun j => ((hm j.val).semianalytic ha).1),
    semianalytic_union (fun j => ((hm j.val).semianalytic ha).2)⟩

theorem compact_around_signs (ha : RealAtlas C n) (hk : IsCompact K)
    (ho : IsOpen O) (hko : K ⊆ O) (hs : ∀ i, Semianalytic C (S i)) (hl : LocallyFinite S) :
    ∃ U : Set X, IsOpen U ∧ K ⊆ U ∧ closure U ⊆ O ∧ IsCompact (closure U) ∧
      Semianalytic C U ∧ Semianalytic C (closure U) ∧
      ∃ κ : Type, ∃ T : Triangulation U κ, ∀ {x y}, Shared T x y →
        ∀ i, (x.val ∈ S i ↔ y.val ∈ S i) := by
  obtain ⟨U,hu,he,hd,hc,hsu,hcl⟩ := compact_ball_union ha hk ho hko
  obtain ⟨ι,T,ht⟩ := compact_atlas_signs ha hc hcl hs hl
  let j : U → closure U := Set.inclusion subset_closure
  have hj : IsOpenEmbedding j := open_factor IsEmbedding.subtypeVal hu.isOpenEmbedding_subtypeVal
  obtain ⟨κ,V,hv⟩ := restrict_open hj T
  exact ⟨U,hu,he,hd,hc,hsu,hcl,κ,V,fun e => ht (hv e)⟩

theorem real_zero_around (ha : RealAtlas C n) (hk : IsCompact K)
    (ho : IsOpen O) (hko : K ⊆ O) (hs : ∀ i, RealZero C (S i)) (hl : LocallyFinite S) :
    ∃ U : Set X, IsOpen U ∧ K ⊆ U ∧ closure U ⊆ O ∧ IsCompact (closure U) ∧
      ∃ κ : Type, ∃ T : Triangulation U κ, ∀ i, OnFaces T (Subtype.val ⁻¹' S i) := by
  obtain ⟨U,hu,he,hd,hc,_,_,κ,V,hv⟩ :=
    compact_around_signs ha hk ho hko (fun i => semianalytic_zero (hs i)) hl
  exact ⟨U,hu,he,hd,hc,κ,V,fun i => ⟨(realZero_closed ha.2.1 (hs i)).preimage
    continuous_subtypeVal,fun e => (hv e i).mp⟩⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry
