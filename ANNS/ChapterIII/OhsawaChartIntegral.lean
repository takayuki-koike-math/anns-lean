module

public import ANNS.ChapterIII.OhsawaChart

/-! # ANNS III.2.194. Integrating the canonical coefficient with ANNS's volume normalization. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2880000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Ohsawa

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5500
open ComplexTangent ComplexGeometry Filter Set Function
open scoped Topology ContDiff Manifold ComplexOrder ComplexConjugate
open HolBundle HolBundle.Presentation Bidegree Bidegree.WithFrame
open Bidegree.WithFrame.Connection Bidegree.FiberHodge OneOne
open scoped TensorProduct Bundle InnerProductSpace LinearPMap
open Hodge MeasureTheory HodgeVolume GraphCore L2Existence
variable {X : Type} [TopologicalSpace X] {A : Atlas X} {x y : X} {n p q r : ℕ}
open KodairaEmbedding Plurisubharmonic Plurisubharmonic.Strict
variable {b : A.Pure n} {ψ : X → ℝ} {c : ℝ} {K : Set X} {W U : Opens X}
open Metric Positivity
open scoped ENNReal
open DisplayProbe
local notation "I₀" => HolBundle.Line.trivial A
variable {a : OpenPartialHomeomorph X (H n)} (ha : A.Admits ⟨n,a⟩)
    (g : Fundamental.Metric b) (v : Tests (HolBundle.Line.trivial A).data n 0)
variable [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X]

omit [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X] in
theorem chartSet_eq (W : Opens X) :
    (chartSet ha W : Set (H n)) = a.target ∩ a.symm ⁻¹' ((unitChart ha W).val.base : Set X) :=
  rfl

theorem chart_integral (W : Opens X) :
    (∫ x in ((unitChart ha W).val.base : Set X), normSq g (unitMetric A) v x ∂dV g) =
      2 ^ n * ∫ z in (chartSet ha W : Set (H n)), ‖topCoeff ha v W z‖ ^ 2 := by
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal,← integral_const_mul,← integral_complex_ofReal]
  have h : Continuous (normSq g (unitMetric A) v) :=
    Complex.continuous_re.comp (point_continuous g (unitMetric A) v.val v.val)
  rw [integral_subset g ha (f:=fun x => (normSq g (unitMetric A) v x : ℂ)) (unitChart ha W).val.base.isOpen.measurableSet
    (unitChart ha W).val.source (Complex.continuous_ofReal.comp h).stronglyMeasurable,← chartSet_eq ha W]
  apply setIntegral_congr_fun (chartSet ha W).isOpen.measurableSet
  intro z hz
  dsimp only
  rw [← Complex.ofReal_mul]
  exact congrArg Complex.ofReal (topCoeff_density ha g v ⟨z,hz⟩)

variable [T2Space X]

theorem chart_bound (W : Opens X) :
    2 ^ n * (∫ z in (chartSet ha W : Set (H n)), ‖topCoeff ha v W z‖ ^ 2) ≤
    ∫ x in (W : Set X), normSq g (unitMetric A) v x ∂dV g := by
  rw [← chart_integral ha g v W]
  exact setIntegral_mono_set (normSq_integrable _ _ _).integrableOn
    (ae_of_all _ (normSq_nonneg _ _ _)) (Eventually.of_forall (unitChart ha W).property)

include g in
theorem chart_integrable (W : Opens X) :
    IntegrableOn (fun z => ‖topCoeff ha v W z‖ ^ 2) (chartSet ha W : Set (H n))
      MeasureTheory.volume := by
  have d := energy_in_chart g (testChart ha W) (normSq_integrable g (unitMetric A) v)
  have e : IntegrableOn (fun z => 2 ^ n * ‖topCoeff ha v W z‖ ^ 2)
      (chartSet ha W : Set (H n)) MeasureTheory.volume :=
    d.congr_fun (fun z hz => topCoeff_density ha g v ⟨z,hz⟩) (chartSet ha W).isOpen.measurableSet
  simpa only [IntegrableOn,← mul_assoc,inv_mul_cancel₀ (show (2 : ℝ)^n ≠ 0 by positivity),one_mul] using
    e.const_mul ((2 : ℝ) ^ n)⁻¹

end ANNS.ChapterIII.Ohsawa




