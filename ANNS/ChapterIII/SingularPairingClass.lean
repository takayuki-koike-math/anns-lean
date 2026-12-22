module

public import ANNS.ChapterIII.GlobalSingularWeight
public import ANNS.ChapterIII.SingularMetricEquality

/-! # ANNS III.2.112. The local and global weighted integrals descend to almost-everywhere metrics -/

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
variable [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X]

variable {s t : P.SingularMetric}

theorem equal_bundle_forms (he : s.Equivalent t) :
    ∀ᵐ x ∂dV g,s.form x = t.form x :=
  ae_displays g P ((s.definition_2_112 t).mp he)

theorem weightedPair_congr (he : s.Equivalent t) (S : Set X)
    (v w : ∀ x,Fibre g h n q x) :
    weightedPair g h s S v w = weightedPair g h t S v w := by
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae (bundleWeight_ae g h he)] with x hx
  rw [hx]

theorem weightedSquare_congr (he : s.Equivalent t) (S : Set X)
    (v : ∀ x,Fibre g h n q x) :
    weightedSquare g h s S v = weightedSquare g h t S v := by
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae (bundleWeight_ae g h he)] with x hx
  rw [hx]

def pairClass (S : Set X) (v w : ∀ x,Fibre g h n q x) :
    SingularMetric.AlmostEverywhere P → ℂ :=
  Quotient.lift (fun s ↦ weightedPair g h s S v w)
    (fun _ _ he ↦ weightedPair_congr g h he S v w)

def squareClass (S : Set X) (v : ∀ x,Fibre g h n q x) :
    SingularMetric.AlmostEverywhere P → ℝ :=
  Quotient.lift (fun s ↦ weightedSquare g h s S v)
    (fun _ _ he ↦ weightedSquare_congr g h he S v)

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
