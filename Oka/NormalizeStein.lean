module

public import Oka.NormalizeDirect

/-! The normalization of a Stein space is Stein, and its function sheaf has coherent direct image. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Normalize
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan Second FiniteMap
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {p x y : X} {U D : Opens X} {f g : X → ℂ}
variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
variable [NormedAddCommGroup W] [NormedSpace ℂ W]
variable {Z : Set V} {T : Set W} {u : X → V} {v : V → X}
variable {I : Type} [Fintype I]
variable {z w : Branch A}
variable {P Q : Opens (Branch A)}
variable {G : I → X → ℂ} {a : Functions X} {b : Branch A → ℂ}

/-- Direct image with the module action induced by the normalization map. -/
abbrev imageModule (A : Functions X) :=
  push (projectionMap A).ringMap (SheafOfModules.unit (functions A).R)

variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]

theorem coherent (a : Atlas A) : Coherent A.R (imageModule A) := by
  let _ := second a
  exact (normalization a).coherent (atlas a).coherent

theorem stein (a : Atlas A) (h : IsStein A) : IsStein (functions A) := by
  let _ := second a
  exact (normalization a).stein h
end Oka.Grauert.Normalize
