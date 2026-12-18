module

public import Oka.ComponentsDominant

/-! Simultaneous generic incidence on any irreducible subspace of the base. A single closed analytic exceptional set suffices. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Components
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan StalkRing StalkModule AnalyticSets
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {f : TopCat.of X ⟶ TopCat.of Y}
variable {Z E K L : Set X} {P Q W : Set Y} {p : Y} {I : Type}

variable (G : I → Set Y) (P : Set Y)

def excluded (i : I) : Set Y := if P ⊆ G i then ∅ else G i

def jumps := ⋃ i, excluded G P i

omit [TopologicalSpace Y] in
theorem outside (hp : p ∈ P) :
    p ∉ jumps G P ↔ ∀ i, p ∈ G i ↔ P ⊆ G i := by
  constructor
  · intro t i
    refine ⟨fun h => by_contra fun n => t (mem_iUnion.mpr ⟨i,?_⟩),fun j => j hp⟩
    rwa [excluded,ite_eq_right n]
  intro h e
  obtain ⟨i,k⟩ := mem_iUnion.mp e
  by_cases n : P ⊆ G i
  · rw [excluded,ite_eq_left n] at k
    exact k
  rw [excluded,ite_eq_right n] at k
  exact n ((h i).mp k)

variable (l : LocallyFinite G) (t : ∀ i, AnalyticSubset B (G i))
include l in
theorem excluded_local : LocallyFinite (excluded G P) := by
  apply shrink _ l
  intro i
  unfold excluded
  split
  · exact empty_subset _
  exact Subset.rfl

include t in
theorem excluded_analytic : ∀ i, AnalyticSubset B (excluded G P i) := by
  intro i
  unfold excluded
  split
  · exact AnalyticSets.empty B
  exact t i

include l t
theorem jumps_analytic : AnalyticSubset B (jumps G P) :=
  analytic_union _ (excluded_local G P l) (excluded_analytic G P t)

variable [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
variable (b : Atlas B)
include b

theorem dense (a : AnalyticSubset B P) (r : Irreducible B P) :
    closure (P \ jumps G P) = P := by
  apply avoid _ (excluded_local G P l) (excluded_analytic G P t) b a r
  intro i
  unfold excluded
  split
  · exact r.1.not_subset_empty
  exact ‹¬ P ⊆ G i›
end Oka.Grauert.Components
