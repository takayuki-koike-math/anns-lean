module

public import ANNS.ChapterIII.DiscShellTiling

/-! # Globally consistent boundary marks

Mark all triple points and enough additional boundary points. The full
set may be infinite. On each compact disc boundary only finitely many
marks matter, so the compact boundary partition theorem applies unchanged.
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


theorem closed_discs (A : Set X) (h : IsDiscDomain A) : IsCompact (closure A) := by
  let : CompactSpace ↥(Metric.closedBall (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  exact isCompact_iff_compactSpace.mpr h.discHomeo.compactSpace

def Triple (U : Set (Set X)) (M : Set X) : Prop :=
  ∀ A ∈ U, ∀ B ∈ U, ∀ C ∈ U, A ≠ B → A ≠ C → B ≠ C →
    closure A ∩ closure B ∩ closure C ⊆ M

theorem expand_partition {N : Set X} {F : Set (Set X)}
    (p : BoundaryPartition A N F) (h : ∀ x ∈ frontier A, x ∈ N ↔ x ∈ M) :
    BoundaryPartition A M F := by
  refine ⟨p.finite,?_,p.cover,?_⟩
  · intro L hL
    obtain ⟨γ,hc,hi,he,hm⟩ := p.arc L hL
    refine ⟨γ,hc,hi,he,fun t => ?_⟩
    rw [← h (γ t) (p.edge_subset_frontier hL (he ▸ mem_range_self t))]
    exact hm t
  · intro L hL J hJ hn x hx
    exact (h _ (p.edge_subset_frontier hL hx.1)).mp (p.meet _ hL _ hJ hn hx)

include D in
theorem boundary_partitions [T2Space X] :
    ∃ M : Set X, ∃ B : Set X → Set (Set X), Triple U M ∧
      ∀ A ∈ U, BoundaryPartition A M (B A) := by
  choose seed hs hpart using fun A : U => (D.disc _ A.property).exists_boundary_partition
  let M₁ := {x | ∃ A : U, x ∈ seed A ∧ x ∈ frontier A.val}
  let M₂ := {x | ∃ A B C : U, A ≠ B ∧ A ≠ C ∧ B ≠ C ∧
    x ∈ closure A.val ∩ closure B.val ∩ closure C.val}
  let M := M₁ ∪ M₂
  have hf {K : Set X} (hK : IsCompact K) : (M ∩ K).Finite := by
    let I := {A : U | (closure A.val ∩ K).Nonempty}
    have hI : I.Finite := D.finite_near.finite_nonempty_inter_compact hK
    have h₁ := hI.biUnion (t := seed) (fun i _ => hs i)
    have h₂ : (⋃ A ∈ I, ⋃ B ∈ I \ {A}, ⋃ C ∈ I \ {A,B},
        closure A.val ∩ closure B.val ∩ closure C.val).Finite := by
      refine hI.biUnion fun A _ => hI.sdiff.biUnion fun B hB =>
        hI.sdiff.biUnion fun C hC => D.triple _ A.property _ B.property _ C.property ?_ ?_ ?_
      · exact fun e => hB.2 (Subtype.ext e.symm)
      · exact fun e => hC.2 (Or.inl (Subtype.ext e.symm))
      · exact fun e => hC.2 (Or.inr (Subtype.ext e.symm))
    refine (h₁.union h₂).subset ?_
    rintro x ⟨(⟨A,ha,hb⟩|⟨A,B,C,hab,hac,hbc,hx⟩),hk⟩
    · exact Or.inl (mem_iUnion₂.mpr ⟨A,⟨x,frontier_subset_closure hb,hk⟩,ha⟩)
    exact Or.inr (mem_iUnion₂.mpr ⟨A,⟨x,hx.1.1,hk⟩,
      mem_iUnion₂.mpr ⟨B,⟨⟨x,hx.1.2,hk⟩,hab.symm⟩,mem_iUnion₂.mpr
        ⟨C,⟨⟨x,hx.2,hk⟩,fun e => e.elim hac.symm hbc.symm⟩,hx⟩⟩⟩)
  have he (A : Set X) : ∃ B, A ∈ U → BoundaryPartition A M B := by
    by_cases ha : A ∈ U
    · have hfin := hf (closed_discs _ (D.disc _ ha))
      obtain ⟨B,hB⟩ := hpart ⟨A,ha⟩ _ ((hs _).union hfin) subset_union_left
      refine ⟨B,fun _ => expand_partition hB ?_⟩
      intro x hx
      exact ⟨fun h => h.elim (fun h' => Or.inl ⟨⟨A,ha⟩,h',hx⟩) And.left,
        fun h => Or.inr ⟨h,frontier_subset_closure hx⟩⟩
    exact ⟨∅,fun h => (ha h).elim⟩
  choose B hB using he
  refine ⟨M,B,?_,hB⟩
  intro A ha B hb C hc hab hac hbc x hx
  exact Or.inr ⟨⟨A,ha⟩,⟨B,hb⟩,⟨C,hc⟩,mt (congrArg Subtype.val) hab,
    mt (congrArg Subtype.val) hac,mt (congrArg Subtype.val) hbc,hx⟩

end Tiling
end ANNS.ChapterIII.Triangulations.OpenCurve
