module

public import Oka.NormalizeConductorChange
public import Oka.NormalizeConductorStalk
public import Oka.NormalizeEmbedded

/-! Naturality of the conductor square of actual analytic stalks with respect to a local model. -/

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
variable [FiniteDimensional ℂ V]

/-- The quotient ring on the base side. -/
abbrev conductorBase (A : Functions X) (p : X) := baseStalk A p ⧸ conductorIdeal A p

/-- The quotient ring on the normalization side. -/
abbrev conductorImage (A : Functions X) (p : X) :=
  imageStalk A p ⧸ Conductor.upper (baseStalk A p) (imageStalk A p)

abbrev conductorMap (A : Functions X) (p : X) : conductorBase A p →+* conductorImage A p :=
  Conductor.residue _ _

def Model.conductorComparison (m : Model A Z u v p) (a : Atlas A) :
    Conductor.Identification (baseStalk A p) (imageStalk A p)
      (Third.LocalRing Z (u p)) (Third.WeakLocal Z (u p)) :=
  ⟨m.baseEquiv,m.imageEquiv a,m.scalar a⟩

def subspaceConductor (h : ∀ z ∈ Z, AnalyticSetAt Z z) (x : Z) :
    Conductor.Identification (baseStalk (Stein.subspace Z) x) (imageStalk (Stein.subspace Z) x)
      (Third.LocalRing Z x.val) (Third.WeakLocal Z x.val) :=
  (subspace_model h x).choose_spec.conductorComparison (subspace_atlas h)
end Oka.Grauert.Normalize
