module

public import ANNS.ChapterIII.HermitianMeasureChange
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # ANNS III.2.110. Bochner integrals in the two Hermitian volumes -/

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

open OneOne Bidegree NormalCoordinates Complex
open scoped Matrix ComplexOrder ComplexConjugate

namespace HodgeVolume

open MeasureTheory TopologicalSpace Atlas Atlas.Pure HolBundle.Presentation
open scoped ENNReal

variable {A : Atlas X} {b : A.Pure n}
    {c : OpenPartialHomeomorph X (H m)} {d : OpenPartialHomeomorph X (H k)}
    {S T : Set X} {x : X} (g : Fundamental.Metric b)

open Bidegree.FiberHodge

variable (g' : Fundamental.Metric b)

set_option backward.defeqAttrib.useBackward true

variable [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem integrable_change {f : X → E} :
    Integrable f (dV g') ↔ Integrable (fun x ↦ (ratio g g' x) • f x) (dV g) := by
  rw [change_volume g g',integrable_withDensity_iff_integrable_smul'
    (weightRatio_measurable g g') (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  simp only [weightRatio,ENNReal.toReal_ofReal (ratio_pos g g' _).le]

theorem integral_change (f : X → E) :
    ∫ x,f x ∂dV g' = ∫ x,(ratio g g' x) • f x ∂dV g := by
  rw [change_volume g g',integral_withDensity_eq_integral_toReal_smul
    (weightRatio_measurable g g') (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  simp only [weightRatio,ENNReal.toReal_ofReal (ratio_pos g g' _).le]

theorem integrable_div {f : X → ℝ} (hf : Integrable f (dV g)) :
    Integrable (fun x ↦ f x / ratio g g' x) (dV g') := by
  rw [integrable_change g g']
  simpa only [smul_eq_mul,mul_div_cancel₀ _ (ratio_pos g g' _).ne']

theorem integral_div (f : X → ℝ) :
    (∫ x,f x / ratio g g' x ∂dV g') = ∫ x,f x ∂dV g := by
  rw [integral_change g g']
  simp only [smul_eq_mul,mul_div_cancel₀ _ (ratio_pos g g' _).ne']

end HodgeVolume

end ANNS.ChapterIII.ComplexGeometry
