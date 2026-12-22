module

public import ANNS.ChapterIII.NadelGlobalSolve
public import ANNS.ChapterIII.L2GraphCurrent
public import ANNS.ChapterIII.SingularMassCoefficients

/-! # ANNS III.2.135. Truncation of measurable fields on compact sets -/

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

namespace Nadel

open MeasureTheory HodgeVolume
open scoped InnerProductSpace

variable (h : P.Metric)
set_option backward.defeqAttrib.useBackward true

variable (k l : P.Metric)
set_option maxRecDepth 4096


open Multiplier.Growth Plurisubharmonic Plurisubharmonic.Representation
variable {s : P.SingularMetric} {φ ε : X → ℝ} {χ : ℝ → ℝ}

variable [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X] [T2Space X]
    {v : X → ℝ} {w : ∀ x,Fibre g h n (q+1) x}
open L2Existence
open scoped LinearPMap

open DisplayProbe
open LocalDolbeault Positivity TensorProduct
variable {S : Set X} {a : ℕ → P.Metric} {f : ∀ x,Fibre g h p q x}


def truncate (S : Set X) (f : ∀ x,Fibre g h p q x) : ∀ x,Fibre g h p q x :=
  fun x => if x ∈ S then f x else 0

omit [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X] [T2Space X] in
theorem truncate_mem (hx : x ∈ S) : truncate g h S f x = f x := ite_eq_left hx

omit [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X] [T2Space X] in
theorem coeff_truncate (S : Set X) (f : ∀ x,Fibre g h p q x) (d : P.Inside ⊤)
    (i : Slot d.val.dim 1 p q) :
    fieldCoeff g h d (truncate g h S f) i =
      (S.indicator (fun _ => (1 : ℂ)) ∘ d.val.e.symm) * fieldCoeff g h d f i := by
  funext z
  by_cases hz : d.val.e.symm z ∈ S
  · simp [fieldCoeff,truncate,hz]
  · simp [fieldCoeff,truncate,hz]

omit [SigmaCompactSpace X] [T2Space X] in
theorem measurable_truncate (hf : MeasurableCoefficients g h f) (hs : MeasurableSet S) :
    MeasurableCoefficients g h (truncate g h S f) := by
  intro d i
  rw [coeff_truncate]
  exact ((measurable_const.indicator hs).comp_aemeasurable
    ((d.val.e.continuousOn_symm.mono (t := (d.val.domain : Set _))
      (show (d.val.domain : Set _) ⊆ d.val.e.target from fun _ hz => hz.1)).aemeasurable
        (μ := MeasureTheory.volume) d.val.domain.isOpen.measurableSet)).mul (hf d i)

omit [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X] [T2Space X] in
theorem truncate_mass (S : Set X) (s : P.SingularMetric) (f : ∀ x,Fibre g h p q x) :
    fieldMass g h s (truncate g h S f) = S.indicator (fieldMass g h s f) := by
  funext x
  by_cases hx : x ∈ S <;> simp [truncate,fieldMass,hx]

theorem mass_on_compact (hm : LocallyIntegrable (fieldMass g h s f) (dV g))
    (hs : IsCompact S) : Integrable (fieldMass g h s (truncate g h S f)) (dV g) := by
  rw [truncate_mass,integrable_indicator_iff hs.measurableSet]
  exact hm.integrableOn_isCompact hs

theorem truncate_regular (ha : IncreasesTo g a s) (hf : MeasurableCoefficients g h f)
    (hm : LocallyIntegrable (fieldMass g h s f) (dV g)) (hs : IsCompact S) :
    RegularCoefficients g h (truncate g h S f) :=
  regular_coefficients g h ha (measurable_truncate g h hf hs.measurableSet)
    (mass_on_compact g h hm hs)


end Nadel

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
