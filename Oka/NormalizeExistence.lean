module

public import Oka.NormalizeBiholomorphic

/-! Existence of normalization of second countable reduced analytic spaces. -/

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

variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]

/-- The theorem in existence form, including the separation and countability
properties of the resulting space. -/
theorem exists_normalization (a : Atlas A) :
    ∃ (Y : Type) (_ : TopologicalSpace Y) (_ : T2Space Y) (_ : LocallyCompactSpace Y)
      (_ : SecondCountableTopology Y) (B : Functions Y)
      (j : TopCat.of Y ⟶ TopCat.of X) (g : Grauert.Map B A j), IsNormalization g :=
  ⟨Branch A,inferInstance,inferInstance,inferInstance,second a,functions A,
    projection A,projectionMap A,normalization a⟩
end Oka.Grauert.Normalize
