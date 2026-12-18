module

public import Oka.NormalizeConductorComparison
public import Oka.NormalizeExceptional
public import Oka.NormalizeFiniteStalk

/-! The intrinsic conductor of a reduced analytic space, and the conductor square at a point. -/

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

abbrev conductorIdeal (A : Functions X) (p : X) : Ideal (baseStalk A p) :=
  Conductor.lower (baseStalk A p) (imageStalk A p)

theorem conductor_integral (a : Atlas A) (p : X) :
    conductorIdeal A p = Conductor.lower (baseStalk A p) (Closure (baseStalk A p)) :=
  Conductor.lower_congr (integralEquiv a p)

theorem conductor_normal (a : Atlas A) :
    conductorIdeal A p = ⊤ ↔ NormalAt A p :=
  (Conductor.lower_top _ _).trans (normalAt_iff_surjective a).symm

theorem conductor_support (a : Atlas A) :
    {p | conductorIdeal A p ≠ ⊤} = exceptional A :=
  Set.ext fun _ => (conductor_normal a).not

theorem conductor_regular (a : Atlas A) (p : X) :
    ∃ d ∈ nonZeroDivisors (baseStalk A p), d ∈ conductorIdeal A p := by
  obtain ⟨d,hd,h⟩ := stalk_denominator a p
  exact ⟨d,hd,Conductor.lower_mem_of_denominator (S := imageStalk A p) h⟩

theorem conductor_nonzero (a : Atlas A) (p : X) : conductorIdeal A p ≠ ⊥ := by
  have := StalkRing.nontrivial A.trivialThickening p
  obtain ⟨d,hd,e⟩ := conductor_regular a p
  intro t
  rw [t,Ideal.mem_bot] at e
  exact (nonZeroDivisors.ne_zero hd) e

def conductorSquare (a : Atlas A) (p : X) :
    baseStalk A p ≃+* Conductor.compatible (baseStalk A p) (imageStalk A p) :=
  Conductor.square _ _ (scalar_injective a p)
end Oka.Grauert.Normalize
