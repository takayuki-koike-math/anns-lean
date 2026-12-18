module

public import Oka.NormalizeBranchFactor

/-! Every regular scalar survives in every branch, and the branches jointly detect all base elements. -/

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

theorem scalar_regular (a : Atlas A) {d : baseStalk A p}
    (hd : d ∈ nonZeroDivisors (baseStalk A p)) :
    scalarAt A p d ∈ nonZeroDivisors (imageStalk A p) := by
  rw [mem_nonZeroDivisors_iff_right]
  intro z hz
  have e := congrArg (integralEquiv a p) hz
  rw [map_mul,map_zero] at e
  apply (integralEquiv a p).injective
  rw [map_zero]
  apply Subtype.ext
  have h := IsLocalization.map_units (FractionRing (baseStalk A p))
    (⟨d,hd⟩ : nonZeroDivisors (baseStalk A p))
  change IsUnit (algebraMap (baseStalk A p) (FractionRing (baseStalk A p)) d) at h
  rw [← integral_scalar a] at h
  apply h.mul_left_inj.mp
  change _ = 0 * _
  rw [zero_mul]
  exact congrArg Subtype.val e

variable [T2Space X] (a : Atlas A)
include a

theorem branch_nonzero {d : baseStalk A p}
    (hd : d ∈ nonZeroDivisors (baseStalk A p)) (w : Points A p) :
    branchMap w d ≠ 0 := by
  intro e
  obtain ⟨z,hz,h⟩ := branch_separate a w 1
  have he : z * scalarAt A p d = 0 := by
    apply atBranch_ext a
    intro y
    rw [map_mul,atBranch_scalar,map_zero]
    by_cases hy : y = w
    · subst y; rw [e,mul_zero]
    rw [h y hy,zero_mul]
  have h0 := mem_nonZeroDivisors_iff_right.mp (scalar_regular a hd) z he
  rw [h0,map_zero] at hz
  have := StalkRing.nontrivial (functions A).trivialThickening w.val
  exact zero_ne_one hz

theorem branch_detects {x y : baseStalk A p}
    (h : ∀ w : Points A p, branchMap w x = branchMap w y) : x = y := by
  apply scalar_injective a p
  apply atBranch_ext a
  intro w
  rw [atBranch_scalar,atBranch_scalar,h]
end Oka.Grauert.Normalize
