module

public import Oka.NormalizeMinimalEquiv
public import Oka.NormalizeBirational

/-! The map from a component ring to its branch is finite and has a single regular denominator. -/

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

/-- The local ring of the reduced component determined by a branch. -/
abbrev componentRing (w : Points A p) := baseStalk A p ⧸ branchIdeal w

abbrev componentMap (w : Points A p) : componentRing w →+* branchRing w :=
  (branchMap w).kerLift

scoped instance componentAlgebra (w : Points A p) : Algebra (componentRing w) (branchRing w) :=
  (componentMap w).toAlgebra

abbrev toComponent (w : Points A p) : baseStalk A p →+* componentRing w :=
  Ideal.Quotient.mk (branchIdeal w)

theorem component_apply (w : Points A p) (r : baseStalk A p) :
    componentMap w (toComponent w r) = branchMap w r :=
  RingHom.kerLift_mk _ _

theorem component_injective (w : Points A p) : Function.Injective (componentMap w) :=
  (branchMap w).kerLift_injective

variable [T2Space X] (a : Atlas A)
include a

theorem component_finite (w : Points A p) : Module.Finite (componentRing w) (branchRing w) := by
  apply RingHom.finite_algebraMap.mp
  apply RingHom.Finite.of_comp_finite (f := toComponent w)
  exact RingHom.finite_algebraMap.mpr (branch_finite a w)

theorem component_denominator [LocallyCompactSpace X] (w : Points A p) :
    ∃ r ∈ nonZeroDivisors (componentRing w), ∀ x : branchRing w,
      ∃ b, x * componentMap w r = componentMap w b := by
  have : (branchIdeal w).IsPrime := branchIdeal_prime a w
  obtain ⟨d,hd,h⟩ := stalk_denominator a p
  refine ⟨toComponent w d,mem_nonZeroDivisors_iff_ne_zero.mpr ?_,?_⟩
  · intro e
    apply branch_nonzero a hd w
    rw [← component_apply,e,map_zero]
  intro x
  obtain ⟨z,rfl⟩ := atBranch_onto a w x
  obtain ⟨b,hb⟩ := h z
  have k := congrArg (atBranch a w) hb
  rw [map_mul,atBranch_scalar,atBranch_scalar] at k
  exact ⟨toComponent w b,k⟩
end Oka.Grauert.Normalize
