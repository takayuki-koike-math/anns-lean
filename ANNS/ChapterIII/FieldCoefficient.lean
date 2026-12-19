module

public import ANNS.ChapterIII.DualCoordinateBound
public import ANNS.ChapterIII.CanonicalFibreChange

/-! # ANNS III.2.113. The actual coefficient of a fibre section in a local frame -/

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
    [TopologicalSpace (TotalSpace (H r) V)]

namespace Presentation

variable (P : Presentation A V r)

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

variable (a : P.Inside ⊤)

def coefficientAt (i : Slot a.val.dim r p q) (z : a.val.domain) :
    Fibre g h p q (a.val.e.symm z) →ₗ[ℂ] ℂ :=
  (coord i).comp (quotientMap (E := Tests P p q) (F := Fibre g h p q (a.val.e.symm z))
    (Z := Coeff a.val.dim r) (atFibre g h p q (a.val.e.symm z)) (readAt p q a z)
    (atFibre_onto g h p q _) (atFibre_ker g h p q a z).le)

omit [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X] [T2Space X] in
theorem coefficientAt_apply (i : Slot a.val.dim r p q) (z : a.val.domain)
    (v : Tests P p q) :
    coefficientAt g h a i z (atFibre g h p q (a.val.e.symm z) v) =
      coord i (values v.val a z) := by
  rw [coefficientAt,LinearMap.comp_apply,quotientMap_apply]
  rfl

def fieldCoeff (f : ∀ x,Fibre g h p q x) (i : Slot a.val.dim r p q) (z : H a.val.dim) : ℂ :=
  if hz : z ∈ a.val.domain then coefficientAt g h a i ⟨z,hz⟩ (f (a.val.e.symm z)) else 0

omit [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X] [T2Space X] in
theorem fieldCoeff_in (f : ∀ x,Fibre g h p q x) (i : Slot a.val.dim r p q) (z : a.val.domain) :
    fieldCoeff g h a f i z = coefficientAt g h a i z (f (a.val.e.symm z)) := dite_eq_left z.property

/-- Ordinary Lebesgue measurability up to null sets of all chart coefficients. -/
def MeasurableCoefficients (f : ∀ x,Fibre g h p q x) : Prop :=
  ∀ a : P.Inside ⊤,∀ i : Slot a.val.dim r p q,
    AEMeasurable (fieldCoeff g h a f i)
      (MeasureTheory.volume.restrict (a.val.domain : Set _))

omit [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X] [T2Space X] in
theorem coordinate_smooth (v : Tests P p q) (i : Slot a.val.dim r p q) :
    ContDiffOn ℝ ∞ (fun z ↦ coord i (coordinatesAt a z v)) a.val.domain :=
  smooth_coordinate (v.val.val a i.1) ((exteriorBasis _).coord (code i.2.1 i.2.2))

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
