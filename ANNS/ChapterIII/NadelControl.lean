module

public import ANNS.ChapterIII.NadelSlotFibre
public import ANNS.ChapterIII.MultiplierMetric
public import ANNS.ChapterIII.NadelCompactBound

/-! # ANNS III.2.134. A continuous bound for the cutoff energy after changing the volume -/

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

variable (G : Fundamental.Metric b) {p q : ℕ}

def control (a : P.Inside ⊤) (u : Tests P p q) (y : X) : ℝ :=
  ratio G g y * Real.exp (h.weight a.val y) * ‖testField g h u y‖ ^ 2

theorem control_nonneg (a : P.Inside ⊤) (u : Tests P p q) (y : X) :
    0 ≤ control g h G a u y :=
  mul_nonneg (mul_nonneg (ratio_pos _ _ _).le (Real.exp_pos _).le) (sq_nonneg _)

theorem test_square_continuous (u : Tests P p q) :
    Continuous (fun y ↦ ‖testField g h u y‖ ^ 2) := by
  simp only [testField,atFibre_norm_sq]
  exact Complex.continuous_re.comp (point_continuous g h u.val u.val)

theorem control_continuous (ha : ∀ y,y ∈ a.val.base) (u : Tests P p q) :
    Continuous (control g h G a u) := by
  have hw : Continuous (h.weight a.val) :=
    continuous_iff_continuousAt.mpr fun y ↦
      (SingularMetric.ofSmooth h).reference_continuous a.val (ha y)
  exact ((ratio_continuous G g).mul hw.rexp).mul (test_square_continuous g h u)

theorem control_eq (s : P.SingularMetric) (u v : Tests P p q) {f : X → ℂ}
    {y : X} (hy : y ∈ a.val.base)
    (he : testField g h v y = f y • testField g h u y) :
    ratio G g y • fieldMass g h s (testField g h v) y =
      control g h G a u y * ‖f y‖ ^ 2 * Real.exp (-s.weight a.val y) := by
  have hr := s.rebase_weight a.val h hy
  change (s.rebase h).correction y + h.weight a.val y = s.weight a.val y at hr
  have hb : bundleWeight h s y = Real.exp (h.weight a.val y) *
      Real.exp (-s.weight a.val y) := by
    rw [bundleWeight,← Real.exp_add,← hr]
    ring_nf
  rw [smul_eq_mul,fieldMass,he,norm_smul,mul_pow,hb,control]
  ring

end Multiplier

end ANNS.ChapterIII.ComplexGeometry
