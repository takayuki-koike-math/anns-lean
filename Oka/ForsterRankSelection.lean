module

public import Oka.ForsterFibrePrescription

/-! Choosing one closed discrete family which tests all relevant components of all rank loci. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Forster
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein AnalyticSpace ComplexStalk LocalRank AnalyticDimension
variable {X : AnalyticSpace} {M N L : SheafOfModules.{0} X.R} {n d k j : ℕ} {x : X}
variable {E F K Z : Set X} {I J : Type} [Fintype I] [Fintype J]

open AnalyticSets

def Hits (M : SheafOfModules.{0} X.R) (E : Set X) (j : ℕ) :=
  ∀ Z ∈ components X.A (rankLocus M j), (¬ Z ⊆ rankLocus M (j+1)) →
    ∃ x ∈ Z, x ∈ E ∧ number M x = j

theorem Hits.mono (h : Hits M E j) (i : E ⊆ F) : Hits M F j := by
  intro Z l u
  obtain ⟨x,hx,t,w⟩ := h Z l u
  exact ⟨x,hx,i t,w⟩

theorem hit_rank (m : Coherent X.R M) (j : ℕ) :
    ∃ E : Set X, IsClosed E ∧ _root_.IsDiscrete E ∧
      (∀ x ∈ E, number M x = j) ∧ Hits M E j := by
  let G := components X.A (rankLocus M j)
  have pick (Z : Set X) : ∃ T : Set X, (T.Finite ∧ T ⊆ Z) ∧
      (∀ x ∈ T, x ∉ rankLocus M (j+1)) ∧ (¬ Z ⊆ rankLocus M (j+1) → T.Nonempty) := by
    by_cases l : Z ⊆ rankLocus M (j+1)
    · exact ⟨∅,⟨finite_empty,empty_subset _⟩,fun _ t => t.elim,fun u => (u l).elim⟩
    obtain ⟨x,hx,w⟩ := Set.not_subset.mp l
    exact ⟨{x},⟨finite_singleton _,singleton_subset_iff.mpr hx⟩,
      by rintro y (rfl : y = x); exact w,fun _ => singleton_nonempty _⟩
  choose S f g r using pick
  have u (Z) (z : Z ∈ G) (x) (t : x ∈ S Z) : number M x = j :=
    le_antisymm (Nat.le_of_lt_succ (not_le.mp (g Z x t))) (z.1.2.2 ((f Z).2 t))
  obtain ⟨a,b⟩ := selection X.atlas (rank_analytic m j) S fun Z _ => f Z
  refine ⟨⋃ Z ∈ G, S Z,a,b,?_,?_⟩
  · intro x h
    obtain ⟨Z,z,t⟩ := mem_iUnion₂.mp h
    exact u Z z x t
  intro Z z l
  obtain ⟨x,t⟩ := r Z l
  exact ⟨x,(f Z).2 t,mem_iUnion₂.mpr ⟨Z,z,t⟩,u Z z x t⟩

theorem hit_all (m : Coherent X.R M) (k : ℕ) :
    ∃ E : Set X, IsClosed E ∧ _root_.IsDiscrete E ∧
      (∀ x ∈ E, 0 < number M x) ∧ ∀ j, 0 < j → j ≤ k → Hits M E j := by
  induction k with
  | zero => exact ⟨∅,isClosed_empty,finite_empty.isDiscrete,fun _ t => t.elim,fun _ h l => (h.not_ge l).elim⟩
  | succ k ih =>
    obtain ⟨E,e,d,p,h⟩ := ih
    obtain ⟨F,f,l,g,r⟩ := hit_rank m (k+1)
    refine ⟨E ∪ F,e.union f,d.union l e f,?_,?_⟩
    · rintro x (t|t)
      · exact p x t
      · rw [g x t]
        exact Nat.succ_pos _
    intro j hj w
    rcases w.eq_or_lt with rfl|v
    · exact r.mono subset_union_right
    exact (h j hj (Nat.le_of_lt_succ v)).mono subset_union_left
end Oka.Grauert.Forster
