module

public import ANNS.ChapterIII.PointInverseDensity
public import ANNS.ChapterIII.IntegralMetricChange

/-! # ANNS III.2.110. Lemma III.2.110 on a complex manifold -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {n m k : ℕ}

namespace HolBundle

open Atlas Function Matrix Bundle GeometricDescent
open scoped CousinData.Vector Bundle

variable {A : Atlas X} {x : X} {r s t : ℕ}

variable {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    [TopologicalSpace (TotalSpace (H 1) V)]

namespace Presentation

variable (P : Presentation A V 1)

open Bidegree Bidegree.WithFrame
open scoped TensorProduct

variable {U T R : Opens X} {p q : ℕ}

open Bidegree.WithFrame.Connection Bidegree.FiberHodge OneOne
open scoped ComplexOrder ComplexConjugate

variable {P} {b : A.Pure n} (g : Fundamental.Metric b)

namespace Hodge

open MeasureTheory HodgeVolume
open scoped InnerProductSpace

variable (h : P.Metric)
set_option backward.defeqAttrib.useBackward true

set_option maxRecDepth 4096

variable (g' : Fundamental.Metric b)

/-- Both norm statements in Lemma III.2.110, for arbitrary bundle rank. -/
theorem lemma_2_110_norm {E : X → Type} [∀ x, AddCommGroup (E x)]
    [∀ x, Module ℂ (E x)] [TopologicalSpace (TotalSpace (H r) E)]
    {Q : Presentation A E r} (k : Q.Metric) (he : Dominates g' g) (x : X) :
    (∀ (l : ℕ) (v : Fibre g k n l x),
      ratio g g' x * ‖changeFibre g k g' n l x v‖ ^ 2 ≤ ‖v‖ ^ 2) ∧
    (∀ v : Fibre g k n 0 x,ratio g g' x * ‖changeFibre g k g' n 0 x v‖ ^ 2 = ‖v‖ ^ 2) :=
  ⟨fun _ ↦ formula_185 g k g' he x,formula_185_eq g k g' x⟩

/-- For a positive line bundle, all four conclusions of the lemma.
`ratio` is the actual ratio of volume measures, by `change_volume`. -/
theorem lemma_2_110 (hp : h.IsPositive) (he : Dominates g' g) (x : X) :
    (∀ (l : ℕ) (v : Fibre g h n l x),
      ratio g g' x * ‖changeFibre g h g' n l x v‖ ^ 2 ≤ ‖v‖ ^ 2) ∧
    (∀ v : Fibre g h n 0 x,ratio g g' x * ‖changeFibre g h g' n 0 x v‖ ^ 2 = ‖v‖ ^ 2) ∧
    (∀ (l : ℕ) (u : Fibre g h n (l+1) x),
      ratio g g' x * inverseEnergy g' h hp x (changeFibre g h g' n (l+1) x u) ≤
        inverseEnergy g h hp x u) ∧
    (∀ u : Fibre g h n 1 x,
      ratio g g' x * inverseEnergy g' h hp x (changeFibre g h g' n 1 x u) =
        inverseEnergy g h hp x u) :=
  ⟨fun _ ↦ formula_185 g h g' he x, formula_185_eq g h g' x,
    fun _ ↦ formula_186 g h g' hp he x, formula_186_eq g h g' hp x⟩

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
