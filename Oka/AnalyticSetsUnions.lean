module

public import Oka.AnalyticSetsDifference

/-! Finite unions and their irreducible subsets. The irreducibility test applies to arbitrary subsets of the ambient analytic space. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSets
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan StalkRing StalkModule _root_.Oka.Grauert.Nullstellensatz
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {U V W : Opens Y} {p : Y} {E : Set Y}
variable {T : Type} {Z L : Set Y}
variable {K F : Set Y} {G P : Set (Set Y)}

theorem union (a : AnalyticSubset B E) (t : AnalyticSubset B Z) :
    AnalyticSubset B (E ∪ Z) :=
  analytic_iff_equations.mpr fun p =>
    (analytic_iff_equations.mp a p).union (analytic_iff_equations.mp t p)

theorem inter (a : AnalyticSubset B E) (t : AnalyticSubset B Z) :
    AnalyticSubset B (E ∩ Z) :=
  analytic_iff_equations.mpr fun p =>
    (analytic_iff_equations.mp a p).inter (analytic_iff_equations.mp t p)

theorem empty (B : Functions Y) : AnalyticSubset B ∅ :=
  analytic_iff_equations.mpr (EquationsAt.empty B)

theorem finite_union (f : G.Finite) (a : ∀ Z ∈ G, AnalyticSubset B Z) :
    AnalyticSubset B (⋃₀ G) := by
  induction G, f using Set.Finite.induction_on with
  | empty => rw [sUnion_empty]; exact empty B
  | @insert Z G _ _ ih =>
    rw [sUnion_insert]
    exact union (a Z (mem_insert _ _)) (ih fun _ h => a _ (mem_insert_of_mem _ h))

theorem Irreducible.finite (r : Irreducible B E) (f : G.Finite)
    (a : ∀ Z ∈ G, AnalyticSubset B Z) (i : E ⊆ ⋃₀ G) : ∃ Z ∈ G, E ⊆ Z := by
  induction G, f using Set.Finite.induction_on with
  | empty =>
    rw [sUnion_empty] at i
    exact (r.1.not_subset_empty i).elim
  | @insert Z G _ g ih =>
    rw [sUnion_insert] at i
    have u : ∀ L ∈ G, AnalyticSubset B L := fun _ h => a _ (mem_insert_of_mem _ h)
    rcases r.2 _ _ (a Z (mem_insert _ _)) (finite_union g u) i with h|h
    · exact ⟨Z,mem_insert _ _,h⟩
    obtain ⟨L,l,e⟩ := ih u h
    exact ⟨L,mem_insert_of_mem _ l,e⟩

theorem Irreducible.closed (r : Irreducible B E) : Irreducible B (closureSet B E) := by
  refine ⟨r.1.mono (subset_closure B E),?_⟩
  intro Z L a t i
  exact (r.2 _ _ a t ((subset_closure B E).trans i)).imp (closure_le a) (closure_le t)
end Oka.Grauert.AnalyticSets
