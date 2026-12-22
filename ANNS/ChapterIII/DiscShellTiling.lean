module

public import ANNS.ChapterIII.DiscShellRefinement

/-! # Locally finite disc tilings subordinate to prescribed neighborhoods -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

open Set Function Topology ANNS.SimplicialStars ANNS.Riemann
open scoped Classical Manifold ContDiff
namespace ANNS.ChapterIII.Triangulations.OpenCurve

variable {X : Type} [TopologicalSpace X] {V : X → Set X} {U : Set (Set X)} {A B : Set X}


structure Tiling (V : X → Set X) (U : Set (Set X)) : Prop where
  disc : ∀ A ∈ U, IsDiscDomain A
  disjoint : U.Pairwise Disjoint
  cover : (⋃ A ∈ U, closure A) = univ
  small : ∀ A ∈ U, ∃ x, closure A ⊆ V x
  finite_near : LocallyFinite (fun A : U => closure A.val)
  triple : ∀ A ∈ U, ∀ B ∈ U, ∀ C ∈ U, A ≠ B → A ≠ C → B ≠ C →
    (closure A ∩ closure B ∩ closure C).Finite

variable [ChartedSpace ℂ X] [T2Space X] [IsManifold 𝓘(ℂ) ∞ X]

theorem Family.tiling (D : Family X V) : ∃ U, Tiling V U := by
  choose R hR using D.refinement
  let U := ⋃ i, R i
  have edge {i j : D.I} (h : i ≠ j) {x : X} (hx : x ∈ closure (D.piece i))
      (hy : x ∈ closure (D.piece j)) : x ∈ frontier (closure (D.piece i)) := by
    refine ⟨subset_closure hx,?_⟩
    have hn : D.piece j ⊆ (interior (closure (D.piece i)))ᶜ :=
      fun _ hz hc => disjoint_left.mp ((D.disjoint h).closure_left (D.open_piece j)) (interior_subset hc) hz
    exact closure_minimal hn isOpen_interior.isClosed_compl hy
  refine ⟨U,?_,?_,?_,?_,?_,?_⟩
  · intro A hA
    obtain ⟨i,hi⟩ := mem_iUnion.mp hA
    exact (hR i).domain _ hi
  · intro A hA B hB hne
    obtain ⟨i,hi⟩ := mem_iUnion.mp hA
    obtain ⟨j,hj⟩ := mem_iUnion.mp hB
    by_cases e : i = j
    · subst j
      exact (hR i).disjoint hi hj hne
    exact (D.disjoint e).mono ((hR i).subset _ hi) ((hR j).subset _ hj)
  · refine eq_univ_of_forall fun x => ?_
    obtain ⟨i,hx⟩ := mem_iUnion.mp (D.cover_pieces.ge (mem_univ x))
    rw [← (hR i).cover] at hx
    obtain ⟨A,hA,hx⟩ := mem_iUnion₂.mp hx
    exact mem_iUnion₂.mpr ⟨A,mem_iUnion.mpr ⟨i,hA⟩,hx⟩
  · intro A hA
    obtain ⟨i,hi⟩ := mem_iUnion.mp hA
    obtain ⟨x,hx⟩ := D.small i
    exact ⟨x,(closure_mono ((hR i).subset _ hi)).trans
      ((D.panel_sub i).trans ((D.reserved i).trans hx))⟩
  · intro x
    obtain ⟨N,hN,hf⟩ := D.local_pieces x
    have hf' := hf.biUnion (t := R) (fun i _ => (hR i).finite)
    refine ⟨N,hN,(hf'.preimage (f := fun A : U => A.val) Subtype.val_injective.injOn).subset ?_⟩
    rintro A ⟨x,hx,hx'⟩
    obtain ⟨i,hi⟩ := mem_iUnion.mp A.property
    exact mem_iUnion₂.mpr ⟨i,⟨x,closure_mono ((hR i).subset _ hi) hx,hx'⟩,hi⟩
  · intro A hA B hB C hC hab hac hbc
    obtain ⟨i,hi⟩ := mem_iUnion.mp hA
    obtain ⟨j,hj⟩ := mem_iUnion.mp hB
    obtain ⟨k,hk⟩ := mem_iUnion.mp hC
    have h₁ := closure_mono ((hR i).subset A hi)
    have h₂ := closure_mono ((hR j).subset B hj)
    have h₃ := closure_mono ((hR k).subset C hk)
    by_cases hij : i = j
    · subst j
      by_cases hik : i = k
      · subst k
        exact (hR i).triple _ hi _ hj _ hk hab hac hbc
      exact ((hR i).edge _ hi _ hj hab).subset fun _ hx =>
        ⟨hx.1,edge hik (h₁ hx.1.1) (h₃ hx.2)⟩
    by_cases hik : i = k
    · subst k
      exact ((hR i).edge _ hi _ hk hac).subset fun _ hx =>
        ⟨⟨hx.1.1,hx.2⟩,edge hij (h₁ hx.1.1) (h₂ hx.1.2)⟩
    by_cases hjk : j = k
    · subst k
      exact ((hR j).edge _ hj _ hk hbc).subset fun _ hx =>
        ⟨⟨hx.1.2,hx.2⟩,edge (Ne.symm hij) (h₂ hx.1.2) (h₁ hx.1.1)⟩
    exact (D.triple i j k hij hik hjk).subset fun _ hx => ⟨⟨h₁ hx.1.1,h₂ hx.1.2⟩,h₃ hx.2⟩

end ANNS.ChapterIII.Triangulations.OpenCurve
