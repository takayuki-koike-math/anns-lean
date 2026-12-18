module

public import Oka.ForsterLiftGenerators

/-! Forster's generator bound in terms of the actual dimensions of the rank loci on a possibly nonreduced Stein space. -/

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

theorem zero_generators (m : Coherent X.R M) (a : BoundedBy M 0) :
    ∃ s : Fin 0 → Sec M ⊤, Thickening.Generates M s := by
  refine ⟨fun _ => 0,generates_of_germs X.scalars ?_⟩
  intro x hx
  let _ := fibre_finite m x
  have : Subsingleton (fibre M x) := Module.finrank_zero_iff.mp (Nat.eq_zero_of_le_zero (a x))
  apply generate_of_columns X.T X.scalars M x X.atlas _ m.1
  exact fun _ => ⟨0,Subsingleton.elim _ _⟩

theorem generators_of_estimate (H : IsStein X.A) (m : Coherent X.R M) (a : Estimate M k) :
    ∃ s : Fin k → Sec M ⊤, Thickening.Generates M s := by
  induction k generalizing M with
  | zero => exact zero_generators m a.1
  | succ k ih =>
    obtain ⟨s,e⟩ := quotient_estimate H m a
    obtain ⟨v,g⟩ := ih (quotient_coherent m _) e
    exact lift_generators H m s v g

theorem generators_of_dimension (H : IsStein X.A) (m : Coherent X.R M)
    (b : Bounded X.A univ d) (r : BoundedBy M n) :
    ∃ s : Fin (n+d) → Sec M ⊤, Thickening.Generates M s :=
  generators_of_estimate H m (estimate_of_bounded b r)

theorem finite_iff_of_dimension (H : IsStein X.A) (m : Coherent X.R M)
    (b : Bounded X.A univ d) :
    (∃ (r : ℕ) (s : Fin r → Sec M ⊤), Thickening.Generates M s) ↔
      ∃ n : ℕ, BoundedBy M n := by
  constructor
  · rintro ⟨r,s,g⟩
    exact ⟨r,lower_bound s g⟩
  rintro ⟨n,h⟩
  exact ⟨n+d,generators_of_dimension H m b h⟩

theorem generators_of_locus (H : IsStein X.A) (m : Coherent X.R M)
    (b : Bounded X.A (rankLocus M 1) d) (r : BoundedBy M n) :
    ∃ s : Fin (n+d) → Sec M ⊤, Thickening.Generates M s := by
  apply generators_of_estimate H m
  refine ⟨fun x => (r x).trans (Nat.le_add_right n d),fun j hj _ => ?_⟩
  by_cases h : j ≤ n
  · have i : rankLocus M j ⊆ rankLocus M 1 := fun _ t => Nat.le_trans hj t
    exact (b.subset i).weaken (by omega)
  intro x t
  exact (h (le_trans t (r x))).elim
end Oka.Grauert.Forster
