module

public import Oka.AnalyticDimensionSelection

/-! A single global function nonconstant on every positive-dimensional component and all of its level sets. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticDimension
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing Normalize AnalyticGerm AnalyticSets
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y} {x p : X} {y : Y}
variable {E F K : Set X} {U : Opens X}
variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
variable {d n : ℕ}

omit [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X] in
theorem level (a : Atlas A) (s : A.Global) (c : ℂ) :
    AnalyticSubset A {x | A.val s x = c} := by
  intro p
  refine ⟨⊤,trivial,1,fun _ => s - a.scalars c,?_⟩
  rintro ⟨x,hx⟩
  change A.ev (U := ⊤) ⟨x,trivial⟩ s = c ↔ ∀ _ : Fin 1, A.ev (U := ⊤) ⟨x,hx⟩ (s - a.scalars c) = 0
  simp only [map_sub, a.ev_scalars, sub_eq_zero, forall_const]

theorem separating_components (a : Atlas A) (H : IsStein A) (h : AnalyticSubset A E) :
    ∃ s : A.Global, ∀ Z ∈ components A E, ∀ c : ℂ,
      (∀ x ∈ Z, A.val s x = c) → Z.Subsingleton := by
  have pair (Z : Set X) : ∃ T : Set X,
      (T.Finite ∧ T ⊆ Z) ∧ (T.Subsingleton → Z.Subsingleton) := by
    by_cases b : Z.Subsingleton
    · exact ⟨∅,⟨finite_empty,empty_subset _⟩,fun _ => b⟩
    obtain ⟨x,hx,y,hy,w⟩ := Set.not_subsingleton_iff.mp b
    exact ⟨{x,y},⟨(Set.finite_singleton y).insert x,insert_subset hx (singleton_subset_iff.mpr hy)⟩,
      fun k => (w (k (mem_insert _ _) (mem_insert_of_mem _ rfl))).elim⟩
  choose S f k using pair
  obtain ⟨u,v⟩ := selection a h S fun Z _ => f Z
  obtain ⟨s,t⟩ := separating_discrete a H u v
  refine ⟨s,fun Z w c e => k Z ?_⟩
  have l : S Z ⊆ ⋃ Y ∈ components A E, S Y := fun _ t => mem_iUnion₂.mpr ⟨Z,w,t⟩
  exact fun x hx y hy => t (l hx) (l hy) ((e x ((f Z).2 hx)).trans (e y ((f Z).2 hy)).symm)

theorem lower_all_levels (a : Atlas A) (H : IsStein A) (h : AnalyticSubset A E)
    (b : Bounded A E (d+1)) : ∃ s : A.Global, ∀ c : ℂ,
      Bounded A (E ∩ {x | A.val s x = c}) d := by
  obtain ⟨s,u⟩ := separating_components a H h
  exact ⟨s,fun c => cut_bound a h b (AnalyticSets.inter h (level a s c)) inter_subset_left
    fun Z z w => u Z z c fun _ k => (w k).2⟩
end Oka.Grauert.AnalyticDimension
