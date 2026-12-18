module

public import Oka.AnalyticDimensionSelection

/-! Closed discrete selections meeting prescribed subsets of the irreducible components. -/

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

theorem meets (a : Atlas A) (h : AnalyticSubset A E) (K : Set X) :
    ∃ D : Set X, IsClosed D ∧ _root_.IsDiscrete D ∧ D ⊆ E ∩ K ∧
      ∀ Z ∈ components A E, (Z ∩ K).Nonempty → (Z ∩ D).Nonempty := by
  have pick (Z : Set X) : ∃ T : Set X, T.Finite ∧ T ⊆ Z ∩ K ∧
      ((Z ∩ K).Nonempty → T.Nonempty) := by
    by_cases t : (Z ∩ K).Nonempty
    · obtain ⟨x,hx⟩ := t
      exact ⟨{x},finite_singleton x,singleton_subset_iff.mpr hx,fun _ => singleton_nonempty x⟩
    exact ⟨∅,finite_empty,empty_subset _,fun b => (t b).elim⟩
  choose S f g r using pick
  obtain ⟨u,v⟩ := selection a h S (fun Z _ => ⟨f Z,(g Z).trans inter_subset_left⟩)
  refine ⟨_,u,v,?_,?_⟩
  · intro x hx
    obtain ⟨Z,z,t⟩ := mem_iUnion₂.mp hx
    exact ⟨z.1.2.2 (g Z t).1,(g Z t).2⟩
  intro Z z w
  obtain ⟨x,hx⟩ := r Z w
  exact ⟨x,(g Z hx).1,mem_iUnion₂.mpr ⟨Z,z,hx⟩⟩

theorem meets_many (a : Atlas A) (G : ℕ → Set X) (h : ∀ j, AnalyticSubset A (G j))
    (K : ℕ → Set X) (k : ℕ) :
    ∃ D : Set X, IsClosed D ∧ _root_.IsDiscrete D ∧
      (∀ x ∈ D, ∃ j, 0 < j ∧ j ≤ k ∧ x ∈ G j ∩ K j) ∧
      ∀ j, 0 < j → j ≤ k → ∀ Z ∈ components A (G j),
        (Z ∩ K j).Nonempty → (Z ∩ (D ∩ K j)).Nonempty := by
  induction k with
  | zero => exact ⟨∅,isClosed_empty,finite_empty.isDiscrete,fun _ t => t.elim,fun _ p l => (p.not_ge l).elim⟩
  | succ k ih =>
    obtain ⟨D,u,v,w,t⟩ := ih
    obtain ⟨L,l,r,i,g⟩ := meets a (h (k+1)) (K (k+1))
    refine ⟨D ∪ L,u.union l,v.union r u l,?_,?_⟩
    · rintro x (hx|hx)
      · obtain ⟨j,p,a,b⟩ := w x hx
        exact ⟨j,p,a.trans (Nat.le_succ _),b⟩
      exact ⟨_,Nat.succ_pos _,le_rfl,i hx⟩
    intro j p b Z z m
    rcases b.eq_or_lt with rfl|e
    · obtain ⟨x,hx,d⟩ := g Z z m
      exact ⟨x,hx,Or.inr d,(i d).2⟩
    obtain ⟨x,hx,d,s⟩ := t j p (Nat.le_of_lt_succ e) Z z m
    exact ⟨x,hx,Or.inl d,s⟩
end Oka.Grauert.AnalyticDimension
