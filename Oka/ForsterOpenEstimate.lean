module

public import Oka.ForsterSupportDimension
public import Oka.AnalyticDimensionMeet

/-! Ranks and component bounds tested only where a generating family is required. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Forster
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein AnalyticSpace ComplexStalk LocalRank AnalyticDimension AnalyticSets
variable {X : AnalyticSpace} {M N L : SheafOfModules.{0} X.R} {n d k j : ℕ} {x : X}
variable {E F K Z : Set X} {I J : Type} [Fintype I] [Fintype J]
variable {U : Set X}

def EstimateOn (M : SheafOfModules.{0} X.R) (U : Set X) (k : ℕ) : Prop :=
  (∀ x ∈ U, number M x ≤ k) ∧
    ∀ j, 0 < j → j ≤ k → ∀ Z ∈ parts X.A (rankLocus M j),
      (Z ∩ U).Nonempty → Bounded X.A Z (k-j)

theorem Estimate.onSet (a : Estimate M k) (U : Set X) : EstimateOn M U k :=
  ⟨fun x _ => a.1 x,fun j p b _ z _ => (a.2 j p b).subset z.2.2⟩

theorem estimate_on (b : Bounded X.A univ d) (r : ∀ x ∈ U, number M x ≤ n) :
    EstimateOn M U (n+d) := by
  refine ⟨fun x hx => (r x hx).trans (Nat.le_add_right n d),?_⟩
  rintro j hj t Z z ⟨x,hx,v⟩
  have l : j ≤ n := le_trans (z.2.2 hx) (r x v)
  exact (b.subset (subset_univ Z)).weaken (by omega)

def CutsOn (M : SheafOfModules.{0} X.R) (U D : Set X) (k : ℕ) : Prop :=
  ∀ j, 0 < j → j ≤ k → ∀ Z ∈ components X.A (rankLocus M j),
    (Z ∩ U).Nonempty → (¬ Z ⊆ rankLocus M (j+1)) → ∃ x ∈ Z, x ∈ D ∧ number M x = j

theorem cuts_on (m : Coherent X.R M) (u : IsOpen U) (k : ℕ) :
    ∃ D : Set X, IsClosed D ∧ _root_.IsDiscrete D ∧ D ⊆ U ∧
      (∀ x ∈ D, 0 < number M x) ∧ CutsOn M U D k := by
  let K (j : ℕ) := U \ rankLocus M (j+1)
  obtain ⟨D,h,l,w,g⟩ := meets_many X.atlas _ (rank_analytic m) K k
  have s (x : X) (hx : x ∈ D) : x ∈ U ∧ 0 < number M x := by
    obtain ⟨j,p,_,t,v⟩ := w x hx
    exact ⟨v.1,lt_of_lt_of_le p t⟩
  refine ⟨D,h,l,fun x t => (s x t).1,fun x t => (s x t).2,?_⟩
  rintro j hj t Z z ⟨y,hy,v⟩ e
  have f : (Z ∩ K j).Nonempty := by
    by_contra a
    apply e
    apply z.1.2.1.identity X.atlas z.1.1 (rank_analytic m _) hy
    filter_upwards [u.eventually_mem v] with x hx h
    exact by_contradiction fun i => a ⟨x,h,hx,i⟩
  obtain ⟨x,hx,w,t⟩ := g j hj t Z z f
  exact ⟨x,hx,w,le_antisymm (Nat.le_of_lt_succ (not_le.mp t.2)) (z.1.2.2 hx)⟩
end Oka.Grauert.Forster
