module

public import Oka.NormalizeIntegralClosure

/-! Intrinsic integral closure and injectivity of the map on structure stalks. -/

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

/-- The stalk of the direct image of the structure sheaf of the normalization,
as an algebra over the actual structure stalk. No chart is part of the input. -/
theorem exists_integralClosure (a : Atlas A) (p : X) :
    Nonempty (imageStalk A p ≃ₐ[baseStalk A p] Closure (baseStalk A p)) := by
  obtain ⟨_,_,_,_,m⟩ := exists_model a p
  exact ⟨m.normalizationEquiv a⟩

def integralEquiv (a : Atlas A) (p : X) :
    imageStalk A p ≃ₐ[baseStalk A p] Closure (baseStalk A p) :=
  (exists_integralClosure a p).some

theorem integral_scalar (a : Atlas A) (r : baseStalk A p) :
    (integralEquiv a p (scalarAt A p r)).val =
      algebraMap (baseStalk A p) (FractionRing (baseStalk A p)) r :=
  congrArg Subtype.val ((integralEquiv a p).commutes r)

theorem scalar_injective (a : Atlas A) (p : X) : Function.Injective (scalarAt A p) := by
  intro x y e
  apply IsFractionRing.injective (baseStalk A p) (FractionRing (baseStalk A p))
  rw [← integral_scalar a,← integral_scalar a,e]
end Oka.Grauert.Normalize
