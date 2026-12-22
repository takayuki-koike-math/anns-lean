module

public import ANNS.ChapterIII.NadelTopCoefficient

/-! # ANNS III.2.134. Determinant cancellation for the singular weight in a local frame -/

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

variable (P) (U : Opens X)

variable {P U}
open MeasureTheory HodgeVolume
variable {K : Set X}

variable (h : P.Metric)

open scoped InnerProductSpace
variable [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X] [T2Space X]


set_option backward.defeqAttrib.useBackward true
open GraphCore L2Existence
open scoped LinearPMap

open DisplayProbe
set_option maxRecDepth 4096

open scoped ENNReal
set_option maxHeartbeats 2100000

open LocalDolbeault WithLp DisplayProbe.ChernPart


variable (a : P.Inside ⊤) (s : P.SingularMetric)

def readCanonical (f : ∀ y,Fibre g h a.val.dim 0 y) (y : X) : ℂ :=
  fieldCoeff g h a f (canonicalSlot a.val.dim) (a.val.e y)

omit [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X] [T2Space X] in
theorem readCanonical_at (f : ∀ y,Fibre g h a.val.dim 0 y) (z : a.val.domain) :
    readCanonical g h a f (a.val.e.symm z) =
      coefficientAt g h a (canonicalSlot a.val.dim) z (f (a.val.e.symm z)) := by
  rw [readCanonical,a.val.e.right_inv z.property.1,fieldCoeff_in]

omit [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X] [T2Space X] in
theorem readCanonical_mass (f : ∀ y,Fibre g h a.val.dim 0 y) {y : X} (hy : y ∈ a.val.base) :
    (baseEntries g a.val.e (a.val.e y)).det.re * fieldMass g h s f y =
      ‖readCanonical g h a f y‖ ^ 2 * Real.exp (-s.weight a.val y) := by
  suffices H' : ∀ z : a.val.domain,
      ((a.val.baseMetric g).m z).det.re * fieldMass g h s f (a.val.e.symm z) =
        ‖readCanonical g h a f (a.val.e.symm z)‖ ^ 2 *
          Real.exp (-s.weight a.val (a.val.e.symm z)) by
    simpa only [Display.baseMetric,a.val.e.left_inv (a.val.source hy)] using H' ⟨a.val.e y,a.val.to_domain hy⟩
  intro z
  rw [readCanonical_at,fieldMass,mul_left_comm,canonical_coefficient,
    ← s.rebase_weight a.val h (a.val.from_domain z.property)]
  change _ = _ * Real.exp (-((s.rebase h).correction _ + h.weight _ _))
  rw [neg_add,Real.exp_add,bundleWeight,mul_left_comm]

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry