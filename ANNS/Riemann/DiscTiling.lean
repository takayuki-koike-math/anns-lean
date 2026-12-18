module

public import ANNS.Riemann.DiscRefinement

/-! # A finite tiling theorem for compact Riemann surfaces -/

public section

open Set
open scoped Manifold ContDiff
namespace ANNS.Riemann

/-- Global disc faces with disjoint interiors and finitely many points where
three different closed faces are incident. -/
structure DiscTiling {Y : Type*} [TopologicalSpace Y] (U : Set (Set Y)) : Prop
    extends RegularOpenCover U where
  disc : ∀ V ∈ U, IsDiscDomain V
  triple : ∀ V ∈ U, ∀ W ∈ U, ∀ Z ∈ U, V ≠ W → V ≠ Z → W ≠ Z →
    (closure V ∩ closure W ∩ closure Z).Finite

variable {Y : Type*} [TopologicalSpace Y]

theorem DiscTiling.finite_marks {U : Set (Set Y)} (h : DiscTiling U) :
    ∃ M : Set Y, M.Finite ∧
      ∀ V ∈ U, ∀ W ∈ U, ∀ Z ∈ U, V ≠ W → V ≠ Z → W ≠ Z →
        closure V ∩ closure W ∩ closure Z ⊆ M := by
  let M := ⋃ V ∈ U, ⋃ W ∈ U \ {V}, ⋃ Z ∈ U \ {V,W}, closure V ∩ closure W ∩ closure Z
  refine ⟨M,h.finite.biUnion fun V hV => h.finite.sdiff.biUnion fun W hW =>
    h.finite.sdiff.biUnion fun Z hZ => h.triple V hV W hW.1 Z hZ.1
      (fun he => hW.2 he.symm) (fun he => hZ.2 (Or.inl he.symm)) (fun he => hZ.2 (Or.inr he.symm)),?_⟩
  intro V hV W hW Z hZ hvw hvz hwz x hx
  exact mem_iUnion₂.mpr ⟨V,hV,mem_iUnion₂.mpr ⟨W,⟨hW,hvw.symm⟩,
    mem_iUnion₂.mpr ⟨Z,⟨hZ, fun he => he.elim hvz.symm hwz.symm⟩,hx⟩⟩⟩

theorem DiscRefinement.combine {ι : Type*} [Finite ι] {O : ι → Set Y}
    {B : ι → Set (Set Y)} (hb : ∀ i, DiscRefinement (O i) (B i))
    (ho : ∀ i, IsOpen (O i)) (hd : Pairwise (fun i j => Disjoint (O i) (O j)))
    (hc : (⋃ i, closure (O i)) = univ)
    (ht : ∀ i j k, i ≠ j → i ≠ k → j ≠ k →
      (closure (O i) ∩ closure (O j) ∩ closure (O k)).Finite) :
    DiscTiling (⋃ i, B i) := by
  have disc : ∀ V ∈ ⋃ i, B i, IsDiscDomain V := by
    intro V h
    obtain ⟨i,hi⟩ := mem_iUnion.mp h
    exact (hb i).domain _ hi
  have edge {i j : ι} (hij : i ≠ j) {x : Y} (hx : x ∈ closure (O i))
      (hy : x ∈ closure (O j)) : x ∈ frontier (closure (O i)) := by
    refine ⟨subset_closure hx, ?_⟩
    have hn : O j ⊆ (interior (closure (O i)))ᶜ :=
      fun _ hz h => disjoint_left.mp ((hd hij).closure_left (ho j)) (interior_subset h) hz
    exact closure_minimal hn isOpen_interior.isClosed_compl hy
  refine ⟨⟨finite_iUnion fun i => (hb i).finite, fun V hV => (disc V hV).1, ?_, ?_,
    fun V hV => (disc V hV).2.1⟩, disc, ?_⟩
  · intro V hV W hW hne
    obtain ⟨i,hi⟩ := mem_iUnion.mp hV
    obtain ⟨j,hj⟩ := mem_iUnion.mp hW
    by_cases h : i = j
    · subst j; exact (hb i).disjoint hi hj hne
    exact (hd h).mono ((hb i).subset _ hi) ((hb j).subset _ hj)
  · apply eq_univ_of_forall
    intro x
    obtain ⟨i,hx⟩ := mem_iUnion.mp (show x ∈ ⋃ i, closure (O i) by rw [hc]; trivial)
    rw [← (hb i).cover] at hx
    obtain ⟨V,hV,hx⟩ := mem_iUnion₂.mp hx
    exact mem_iUnion₂.mpr ⟨V,mem_iUnion.mpr ⟨i,hV⟩,hx⟩
  · intro V hV W hW Z hZ hvw hvz hwz
    obtain ⟨i,hi⟩ := mem_iUnion.mp hV
    obtain ⟨j,hj⟩ := mem_iUnion.mp hW
    obtain ⟨k,hk⟩ := mem_iUnion.mp hZ
    have h1 := closure_mono ((hb i).subset V hi)
    have h2 := closure_mono ((hb j).subset W hj)
    have h3 := closure_mono ((hb k).subset Z hk)
    by_cases hij : i = j
    · subst j
      by_cases hik : i = k
      · subst k; exact (hb i).triple _ hi _ hj _ hk hvw hvz hwz
      exact ((hb i).edge _ hi _ hj hvw).subset fun _ hx =>
        ⟨hx.1,edge hik (h1 hx.1.1) (h3 hx.2)⟩
    by_cases hik : i = k
    · subst k
      exact ((hb i).edge _ hi _ hk hvz).subset fun _ hx =>
        ⟨⟨hx.1.1,hx.2⟩,edge hij (h1 hx.1.1) (h2 hx.1.2)⟩
    by_cases hjk : j = k
    · subst k
      exact ((hb j).edge _ hj _ hk hwz).subset fun _ hx =>
        ⟨⟨hx.1.2,hx.2⟩,edge (Ne.symm hij) (h2 hx.1.2) (h1 hx.1.1)⟩
    exact (ht i j k hij hik hjk).subset fun _ hx => ⟨⟨h1 hx.1.1,h2 hx.1.2⟩,h3 hx.2⟩

variable [ChartedSpace ℂ Y] [T2Space Y]

namespace DiscAtlas
variable (A : DiscAtlas Y) {s : Fin A.size → ℝ} {P : Set Y}

theorem panel_triple_finite (hr : RegularBoundaryFamily A s P DiscChart.RegularCrossing)
    (i j k : Fin A.size) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    (A.panel s i ∩ A.panel s j ∩ A.panel s k).Finite := by
  have haux {a b c : Fin A.size} (hab : a < b) (hbc : b < c) :
      (A.panel s a ∩ A.panel s b ∩ A.panel s c).Finite :=
    (hr.pair a b hab.ne).1.subset fun _ hx =>
      ⟨A.inter_panel_subset_circle_of_lt hr.admissible hab hx.1,
       A.inter_panel_subset_circle_of_lt hr.admissible hbc ⟨hx.1.2,hx.2⟩⟩
  rcases hij.lt_or_gt with h | h
  · rcases hjk.lt_or_gt with g | g
    · exact haux h g
    rcases hik.lt_or_gt with e | e
    · exact (haux e g).subset fun _ hx => ⟨⟨hx.1.1,hx.2⟩,hx.1.2⟩
    exact (haux e h).subset fun _ hx => ⟨⟨hx.2,hx.1.1⟩,hx.1.2⟩
  rcases hik.lt_or_gt with g | g
  · exact (haux h g).subset fun _ hx => ⟨⟨hx.1.2,hx.1.1⟩,hx.2⟩
  rcases hjk.lt_or_gt with e | e
  · exact (haux e g).subset fun _ hx => ⟨⟨hx.1.2,hx.2⟩,hx.1.1⟩
  exact (haux e h).subset fun _ hx => ⟨⟨hx.2,hx.1.2⟩,hx.1.1⟩

theorem disc_tiling [IsManifold 𝓘(ℂ) ∞ Y]
    (hr : RegularBoundaryFamily A s P DiscChart.RegularCrossing) :
    ∃ U : Set (Set Y), DiscTiling U ∧ ∀ V ∈ U, ∃ i, closure V ⊆ (A.patch i).chart.source := by
  choose B hB using A.piece_refinement hr
  refine ⟨_, DiscRefinement.combine hB (A.isOpen_piece hr.admissible)
    (fun _ _ hij => A.disjoint_piece s hij) (A.iUnion_panel hr.admissible)
    (A.panel_triple_finite hr), ?_⟩
  intro V hV
  obtain ⟨i,hi⟩ := mem_iUnion.mp hV
  exact ⟨i,(closure_mono ((hB i).subset _ hi)).trans (A.panel_subset_source hr.admissible i)⟩

end DiscAtlas

/-- No connectedness, triangulation, or surface classification is assumed. -/
theorem compact_riemann_disc_tiling (Y : Type*) [TopologicalSpace Y] [ChartedSpace ℂ Y]
    [IsManifold 𝓘(ℂ) ∞ Y] [T2Space Y] [CompactSpace Y] :
    ∃ U : Set (Set Y), DiscTiling U := by
  obtain ⟨A⟩ := exists_discAtlas Y
  obtain ⟨s,hr⟩ := exists_regular_boundary_family A ∅ finite_empty
  obtain ⟨U,hU,_⟩ := A.disc_tiling hr
  exact ⟨U,hU⟩

end ANNS.Riemann
