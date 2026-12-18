module

public import Oka.NormalizeBranchRegular

/-! Separate the branches already by germs in the base ring and prove incomparability of their prime ideals. -/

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

/-- The ideal of a branch in the original local ring. -/
def branchIdeal (w : Points A p) : Ideal (baseStalk A p) :=
  RingHom.ker (branchMap w)

variable [T2Space X] (a : Atlas A)
include a

/-- Clear denominators in a selector for one factor of the product algebra. -/
theorem branch_selector (w : Points A p) :
    ∃ r : baseStalk A p, r ∉ branchIdeal w ∧
      ∀ y : Points A p, y ≠ w → r ∈ branchIdeal y := by
  obtain ⟨d,hd,k⟩ := stalk_denominator a p
  obtain ⟨z,hz,h⟩ := branch_separate a w 1
  obtain ⟨b,e⟩ := k z
  have i (y : Points A p) := congrArg (atBranch a y) e
  refine ⟨b,?_,?_⟩
  · intro he
    have u := i w
    rw [map_mul,hz,one_mul,atBranch_scalar,atBranch_scalar] at u
    exact branch_nonzero a hd w (u.trans he)
  intro y hy
  have u := i y
  rw [map_mul,h y hy,zero_mul,atBranch_scalar] at u
  exact u.symm

theorem branchIdeal_le {w y : Points A p} :
    branchIdeal w ≤ branchIdeal y ↔ w = y := by
  refine ⟨fun e => Classical.byContradiction fun h => ?_,by rintro rfl; exact le_rfl⟩
  obtain ⟨r,hr,t⟩ := branch_selector a y
  exact hr (e (t w h))

theorem branchIdeal_prime [LocallyCompactSpace X] (w : Points A p) :
    (branchIdeal w).IsPrime := by
  have := (normalized_domain a w.val).1
  exact RingHom.ker_isPrime _
end Oka.Grauert.Normalize
