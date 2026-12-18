module

public import Oka.NormalizeMinimal

/-! Geometric fibre, number of branches and the domain criterion. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Normalize
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan StalkRing
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {p x y : X} {U D : Opens X} {f g : X → ℂ}
variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
variable [NormedAddCommGroup W] [NormedSpace ℂ W]
variable {Z : Set V} {T : Set W} {u : X → V} {v : V → X}
variable {I : Type} [Fintype I]
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of X)} {E : Set X}
variable {R : Type} [Ring R] {l : Filter V}

variable [T2Space X] [LocallyCompactSpace X] (a : Atlas A)

/-- Analytic branches correspond to the minimal primes of the actual stalk. -/
def minimalEquiv (p : X) : Points A p ≃ minimalPrimes (baseStalk A p) :=
  Equiv.ofBijective (fun w => ⟨branchIdeal w,branch_minimal a w⟩) (by
    constructor
    · intro w y h
      exact (branchIdeal_le a).mp (le_of_eq (congrArg Subtype.val h))
    intro P
    obtain ⟨w,hw⟩ := minimal_branch a P.property
    exact ⟨w,Subtype.ext hw⟩)

theorem minimalEquiv_apply (w : Points A p) :
    (minimalEquiv a p w).val = RingHom.ker (branchMap w) := rfl

include a

theorem branch_count (p : X) :
    (fibre A p).ncard = (minimalPrimes (baseStalk A p)).ncard :=
  Nat.card_congr (minimalEquiv a p)

theorem single_iff_domain :
    Subsingleton (Points A p) ↔ IsDomain (baseStalk A p) := by
  constructor
  · intro e
    have := StalkRing.nontrivial A.trivialThickening p
    let w : Points A p := ⟨lift a p,base_lift a p⟩
    have := (normalized_domain a w.val).1
    have h (r : baseStalk A p) (hr : branchMap w r = 0) : r = 0 := by
      apply branch_detects a
      intro y
      rw [e.elim y w,hr,map_zero]
    have : NoZeroDivisors (baseStalk A p) := by
      constructor
      intro x y hxy
      have k := congrArg (branchMap w) hxy
      rw [map_mul,map_zero] at k
      exact (eq_zero_or_eq_zero_of_mul_eq_zero k).imp (h _) (h _)
    exact NoZeroDivisors.to_isDomain _
  intro k
  obtain ⟨w,hw⟩ := contains_branch a _ (RingHom.ker_isPrime (RingHom.id (baseStalk A p)))
  have e (y : Points A p) : w = y :=
    (branchIdeal_le a).mp fun r hr => (show r = 0 from hw hr).symm ▸ (branchIdeal y).zero_mem
  exact ⟨fun x y => (e x).symm.trans (e y)⟩
end Oka.Grauert.Normalize
