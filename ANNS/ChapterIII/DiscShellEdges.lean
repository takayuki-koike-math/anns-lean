module

public import ANNS.ChapterIII.DiscShellMarks

/-! # Pairing boundary arcs in a locally finite tiling

The union of all the other closed faces is closed by local finiteness.
Hence the face opposite an unmarked boundary point exists, and it remains
constant along an open marked arc.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

open Set Function Topology ANNS.SimplicialStars ANNS.Riemann
open scoped Classical Manifold ContDiff
namespace ANNS.ChapterIII.Triangulations.OpenCurve

variable {X : Type} [TopologicalSpace X] {V : X → Set X} {U : Set (Set X)} {A B : Set X}

namespace Tiling

variable (D : Tiling V U) {M L J : Set X}


include D

theorem closed_rest {F : Set (Set X)} (hF : F ⊆ U) :
    IsClosed (⋃ A ∈ F, closure A) := by
  have e : (⋃ A ∈ F, closure A) = ⋃ A : F, closure A.val := by ext; simp
  rw [e]
  exact (D.finite_near.comp_injective (Set.inclusion_injective hF)).isClosed_iUnion
    (fun _ => isClosed_closure)

theorem meet (ha : A ∈ U) (hb : B ∈ U) (ne : A ≠ B) :
    closure A ∩ closure B = frontier A ∩ frontier B := by
  have hd := D.disjoint ha hb ne
  have ho := (D.disc _ ha).1
  have hp := (D.disc _ hb).1
  refine Subset.antisymm ?_ (inter_subset_inter frontier_subset_closure frontier_subset_closure)
  rw [ho.frontier_eq,hp.frontier_eq]
  rintro x ⟨h₁,h₂⟩
  exact ⟨⟨h₁,disjoint_left.mp (hd.symm.closure_left ho) h₂⟩,
    ⟨h₂,disjoint_left.mp (hd.closure_left hp) h₁⟩⟩

theorem partner (ha : A ∈ U) {x : X} (hx : x ∈ frontier A) :
    ∃ B ∈ U, B ≠ A ∧ x ∈ closure B := by
  let F := ⋃ B ∈ U \ {A}, closure B
  have hc : IsClosed F := D.closed_rest sdiff_subset
  have h : Fᶜ ⊆ closure A := by
    intro y hy
    obtain ⟨B,hb,h⟩ := mem_iUnion₂.mp (D.cover.ge (mem_univ y))
    by_cases e : B = A
    · exact e ▸ h
    exact (hy (mem_iUnion₂.mpr ⟨B,⟨hb,e⟩,h⟩)).elim
  have hm : x ∈ F := by
    by_contra hn
    have hi := interior_maximal h hc.isOpen_compl
    rw [(D.disc _ ha).2.1] at hi
    rw [(D.disc _ ha).1.frontier_eq] at hx
    exact hx.2 (hi hn)
  obtain ⟨B,⟨hb,he⟩,hy⟩ := mem_iUnion₂.mp hm
  exact ⟨B,hb,he,hy⟩

variable [T2Space X] (hM : Triple U M)
include hM

theorem common_arc (ha : A ∈ U) (hb : B ∈ U)
    (hl : IsMarkedArc M L) (he : L ⊆ frontier A)
    {x : X} (hx : x ∈ L \ M) (hx' : x ∈ frontier B) : L ⊆ frontier B := by
  by_cases hab : A = B
  · exact hab ▸ he
  let F := ⋃ C ∈ (U \ {A}) \ {B}, closure C
  have hF : IsClosed F := D.closed_rest (sdiff_subset.trans sdiff_subset)
  have hcov : L \ M ⊆ closure B ∪ F := by
    intro y hy
    obtain ⟨C,hc,hn,h⟩ := D.partner ha (he hy.1)
    by_cases e : C = B
    · exact Or.inl (e ▸ h)
    exact Or.inr (mem_iUnion₂.mpr ⟨C,⟨⟨hc,hn⟩,e⟩,h⟩)
  have hsub : L \ M ⊆ closure B := by
    intro y hy
    by_contra hn
    obtain ⟨z,hz,hb',hf⟩ := isPreconnected_closed_iff.mp hl.isPreconnected_sdiff
      _ _ isClosed_closure hF hcov ⟨x,hx,frontier_subset_closure hx'⟩
        ⟨y,hy,(hcov hy).resolve_left hn⟩
    obtain ⟨C,⟨⟨hc,hca⟩,hcb⟩,h⟩ := mem_iUnion₂.mp hf
    exact hz.2 (hM _ ha _ hb _ hc hab (Ne.symm hca) (Ne.symm hcb)
      ⟨⟨frontier_subset_closure (he hz.1),hb'⟩,h⟩)
  have hsub' : L ⊆ closure B := by
    rw [← hl.closure_sdiff]
    exact closure_minimal hsub isClosed_closure
  intro y hy
  have hm : y ∈ closure A ∩ closure B := ⟨frontier_subset_closure (he hy),hsub' hy⟩
  rw [D.meet ha hb hab] at hm
  exact hm.2

variable {F : Set X → Set (Set X)}
    (hp : ∀ A ∈ U, BoundaryPartition A M (F A))
include hp

theorem arc_inclusion (ha : A ∈ U) (hb : B ∈ U) (hl : L ∈ F A) (hj : J ∈ F B)
    {x : X} (hx : x ∈ L) (hy : x ∈ J) (hn : x ∉ M) : L ⊆ J := by
  have h := (hp _ ha).arc _ hl
  have hs := D.common_arc hM ha hb h ((hp _ ha).edge_subset_frontier hl)
    ⟨hx,hn⟩ ((hp _ hb).edge_subset_frontier hj hy)
  have hsub := (hp _ hb).subset_edge_of_meet h.isPreconnected_sdiff
    (sdiff_subset_sdiff hs (Subset.refl M)) hj ⟨x,⟨hx,hn⟩,hy⟩
  exact h.closure_sdiff ▸ closure_minimal hsub ((hp _ hb).arc _ hj).isClosed

theorem edges : EdgeFamily M (⋃ A ∈ U, F A) := by
  constructor
  · intro L hL
    obtain ⟨A,ha,hl⟩ := mem_iUnion₂.mp hL
    exact (hp _ ha).arc _ hl
  intro L hL J hJ hne x hx
  obtain ⟨A,ha,hl⟩ := mem_iUnion₂.mp hL
  obtain ⟨B,hb,hj⟩ := mem_iUnion₂.mp hJ
  by_contra hn
  exact hne (Subset.antisymm (D.arc_inclusion hM hp ha hb hl hj hx.1 hx.2 hn)
    (D.arc_inclusion hM hp hb ha hj hl hx.2 hx.1 hn))

end Tiling
end ANNS.ChapterIII.Triangulations.OpenCurve
