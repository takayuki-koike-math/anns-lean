module

public import ANNS.ChapterIII.NadelWeightedTop

/-! # ANNS III.2.135. Mass bounds for sums of locally square-integrable fields -/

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


variable {w' : ∀ x,Fibre g h p q x}
open scoped ENNReal


omit [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X] [T2Space X] in
theorem coeff_sub (d : P.Inside ⊤) (i : Slot d.val.dim 1 p q) :
    fieldCoeff g h d (f-w') i = fieldCoeff g h d f i - fieldCoeff g h d w' i := by
  funext z
  by_cases hz : z ∈ d.val.domain <;> simp [fieldCoeff,hz]

omit [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X] [T2Space X] in
theorem measurable_sub (hf : MeasurableCoefficients g h f) (hw : MeasurableCoefficients g h w') :
    MeasurableCoefficients g h (f-w') := by
  intro d i
  rw [coeff_sub]
  exact (hf d i).sub (hw d i)

omit [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X] [T2Space X] in
theorem mass_sub_bound (s : P.SingularMetric) (f w : ∀ x,Fibre g h p q x) (y : X) :
    ‖fieldMass g h s (f-w) y‖ ≤
      2 * (fieldMass g h s f y + fieldMass g h s w y) := by
  rw [fieldMass,fieldMass,fieldMass,Real.norm_eq_abs,abs_of_nonneg
    (mul_nonneg (bundleWeight_pos _ _ _).le (sq_nonneg _)),← mul_add,mul_left_comm (2:ℝ),
    Pi.sub_apply]
  apply mul_le_mul_of_nonneg_left _ (bundleWeight_pos _ _ _).le
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2).trans ?_
  nlinarith [sq_nonneg (‖f y‖ - ‖w y‖)]

theorem integrable_mass_sub (ha : IncreasesTo g a s)
    (hf : MeasurableCoefficients g h f) (hw : MeasurableCoefficients g h w')
    (hm : Integrable (fieldMass g h s f) (dV g))
    (hm' : Integrable (fieldMass g h s w') (dV g)) :
    Integrable (fieldMass g h s (f-w')) (dV g) := by
  obtain ⟨u,hu,_⟩ := realize_current g h ha hf hm
  obtain ⟨v,hv,_⟩ := realize_current g h ha hw hm'
  have ht : Represents g (a 0) (u-v) (transferField g h (a 0) (f-w')) := by
    convert hu.sub g (a 0) hv using 1
    funext x
    simp [transferField]
  have he := ht.mass_ae g (a 0) s
  rw [transferField_mass] at he
  exact ((hm.add hm').const_mul 2).mono'
    ((singularMass_measurable g (a 0) s (u-v)).congr he)
    (ae_of_all _ (mass_sub_bound g h s f w'))

theorem local_mass_sub (ha : IncreasesTo g a s)
    (hf : MeasurableCoefficients g h f) (hw : MeasurableCoefficients g h w')
    (hm : LocallyIntegrable (fieldMass g h s f) (dV g))
    (hm' : LocallyIntegrable (fieldMass g h s w') (dV g)) :
    LocallyIntegrable (fieldMass g h s (f-w')) (dV g) := by
  let := A.locallyCompact
  rw [locallyIntegrable_iff]
  intro K hK
  have hi := integrable_mass_sub g h ha (measurable_truncate g h hf hK.measurableSet)
    (measurable_truncate g h hw hK.measurableSet) (mass_on_compact g h hm hK)
    (mass_on_compact g h hm' hK)
  rw [show truncate g h K f - truncate g h K w' = truncate g h K (f-w') by
    funext x; by_cases hx : x ∈ K <;> simp [truncate,hx],truncate_mass,
    integrable_indicator_iff hK.measurableSet] at hi
  exact hi


end Nadel

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
