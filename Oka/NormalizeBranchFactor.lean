module

public import Oka.NormalizeBranchProduct

/-! Each ring of a branch is a finite quotient of the integral closure. -/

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

variable [T2Space X] (a : Atlas A)

def atBranch (w : Points A p) : imageStalk A p →ₐ[baseStalk A p] branchRing w where
  toFun z := fibreProduct a p z w
  map_one' := congrFun (map_one _) w
  map_zero' := congrFun (map_zero _) w
  map_mul' x y := congrFun (map_mul _ x y) w
  map_add' x y := congrFun (map_add _ x y) w
  commutes' r := fibreProduct_scalar a r w

theorem atBranch_scalar (w : Points A p) (r : baseStalk A p) :
    atBranch a w (scalarAt A p r) = branchMap w r :=
  fibreProduct_scalar a r w

theorem atBranch_onto (w : Points A p) : Function.Surjective (atBranch a w) := by
  intro x
  refine ⟨(fibreProduct a p).symm (Pi.single w x),?_⟩
  change fibreProduct a p _ w = x
  rw [AlgEquiv.apply_symm_apply,Pi.single_eq_same]

theorem atBranch_ext {z y : imageStalk A p}
    (h : ∀ w : Points A p, atBranch a w z = atBranch a w y) : z = y :=
  (fibreProduct a p).injective (funext h)

include a in
theorem branch_finite (w : Points A p) :
    Module.Finite (baseStalk A p) (branchRing w) := by
  have := finite_stalk a p
  exact Module.Finite.of_surjective (atBranch a w).toLinearMap (atBranch_onto a w)

theorem branch_separate (w : Points A p) (x : branchRing w) :
    ∃ z : imageStalk A p, atBranch a w z = x ∧
      ∀ y : Points A p, y ≠ w → atBranch a y z = 0 := by
  refine ⟨(fibreProduct a p).symm (Pi.single w x),?_,?_⟩
  · change fibreProduct a p _ w = x
    rw [AlgEquiv.apply_symm_apply,Pi.single_eq_same]
  intro y hy
  change fibreProduct a p _ y = 0
  rw [AlgEquiv.apply_symm_apply,Pi.single_eq_of_ne hy]
end Oka.Grauert.Normalize
