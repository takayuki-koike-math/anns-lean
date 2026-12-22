module

public import ANNS.ChapterIII.NadelControl

/-! # ANNS III.2.134. Local L² input controls the derivative in the singular metric -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry
open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed Filter Set MeasureTheory
open WeightedIntegral
open scoped Topology Classical ENNReal

namespace Multiplier

open PointBlowup Hardy ComplexTangent HodgeVolume
open scoped ContDiff NNReal
variable {X : Type} [TopologicalSpace X] {A : Atlas X} {x : X} {n k : ℕ}
    (c : Center A x n)

open HolBundle HolBundle.Presentation HolBundle.Presentation.Hodge CauchyRiemann
open Bundle
variable {V : X → Type} [∀ y,AddCommGroup (V y)] [∀ y,Module ℂ (V y)]
    [TopologicalSpace (TotalSpace (H 1) V)] {P : Presentation A V 1}
open Bidegree Bidegree.WithFrame DisplayProbe
open scoped TensorProduct
variable {U : Opens X} {χ : X → ℝ} {a : P.Inside ⊤}
variable {b : A.Pure k} (g : Fundamental.Metric b) (h : P.Metric)

variable (G : Fundamental.Metric b) [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X]
    {p q : ℕ} {K : Set X} {φ : X → EReal}

theorem derivative_integrable (ha : ∀ y,y ∈ a.val.base)
    {s : P.SingularMetric} {δ : X → ℝ} (hd : ContinuousOn δ K)
    (hφ : ∀ᵐ y ∂dV G, φ y + δ y = (s.weight a.val y : EReal))
    (hk : IsCompact K) (hw : K ⊆ U) (u v : Tests P p q)
    (ho : ∀ y ∉ K, testField g h v y = 0)
    {f : X → ℂ} (he : ∀ y, testField g h v y = f y • testField g h u y)
    (hi : (∫⁻ y in (U : Set X), WeightedIntegral.density f φ y ∂dV G) < ⊤) :
    Integrable (fieldMass g h s (testField g h v)) (dV g) := by
  apply (integrable_change G g).mpr
  apply compact_weight hk hw (control_continuous g h G ha u).continuousOn
    (fun y _ ↦ control_nonneg g h G a u y) hd hφ _ _ (fun y _ ↦
      control_eq g h G s u v (ha y) (he y)) hi
  · exact ((ratio_continuous G g).aestronglyMeasurable.mul
      ((bundleWeight_measurable G h s).aestronglyMeasurable.mul
        (test_square_continuous g h v).aestronglyMeasurable))
  · intro y hy
    simp only [fieldMass,ho y hy,norm_zero,zero_pow (by decide : 2 ≠ 0),mul_zero,smul_zero]

end Multiplier

end ANNS.ChapterIII.ComplexGeometry
