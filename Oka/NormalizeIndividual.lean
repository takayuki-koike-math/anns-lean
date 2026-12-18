module

public import Oka.NormalizeComponentRing

/-! The actual ring on a single branch is canonically the integral closure after quotienting by the corresponding minimal prime. -/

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

include a in
theorem branch_integralClosure (w : Points A p) :
    Nonempty (branchRing w ≃ₐ[componentRing w] Closure (componentRing w)) := by
  obtain ⟨hd,hi⟩ := normalized_domain a w.val
  have := component_finite a w
  exact birational_closure (component_injective w) (component_denominator a w)

/-- An individual branch ring is the integral closure of the local ring
modulo its associated minimal prime, over that very quotient. -/
def branchEquiv (w : Points A p) :
    branchRing w ≃ₐ[componentRing w] Closure (componentRing w) :=
  (branch_integralClosure a w).some

theorem branchEquiv_scalar (w : Points A p) (r : baseStalk A p) :
    (branchEquiv a w (branchMap w r)).val =
      algebraMap (componentRing w) (FractionRing (componentRing w)) (toComponent w r) :=
  congrArg Subtype.val ((branchEquiv a w).commutes (toComponent w r))

theorem branchEquiv_unique (w : Points A p)
    (e : branchRing w ≃ₐ[componentRing w] Closure (componentRing w)) :
    e = branchEquiv a w := by
  obtain ⟨d,hd,h⟩ := component_denominator a w
  ext x
  obtain ⟨b,hb⟩ := h x
  have k (u : branchRing w ≃ₐ[componentRing w] Closure (componentRing w)) :
      (u x).val * algebraMap _ (FractionRing (componentRing w)) d =
        algebraMap _ (FractionRing (componentRing w)) b := by
    have t := congrArg u hb
    rw [map_mul] at t
    exact congrArg Subtype.val (show u x * algebraMap _ (Closure (componentRing w)) d =
        algebraMap _ (Closure (componentRing w)) b by
      rw [← u.commutes,← u.commutes]
      exact t)
  exact (IsLocalization.map_units (FractionRing (componentRing w))
    (⟨d,hd⟩ : nonZeroDivisors (componentRing w))).mul_left_inj.mp
    ((k e).trans (k (branchEquiv a w)).symm)
end Oka.Grauert.Normalize
