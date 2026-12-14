module

public import ANNS.ChapterI.EllipticBundleLocalization
public import ANNS.ChapterI.EllipticLocalDifferences

/-! # Smooth compact scalar cutoffs for a bundle partition

Extending only the weight isolates the unweighted coordinate values needed in the equation.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Topology Bundle TopologicalSpace MeasureTheory
open scoped ContDiff Manifold

namespace ANNS.SmoothBundle.CoordinateCover
open ANNS.SmoothFields ANNS.SmoothPartials ANNS.EllipticLocal

variable {n r : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Fin n → ℝ) M]
    {B : M → Type*} [∀ x,AddCommGroup (B x)] [∀ x,Module ℂ (B x)]
    [∀ x,TopologicalSpace (B x)] [TopologicalSpace (TotalSpace (Fin r → ℂ) B)]
    [FiberBundle (Fin r → ℂ) B] [VectorBundle ℂ (Fin r → ℂ) B]
    (C : CoordinateCover (E := Fin n → ℝ) (r := r) B)
    (P : SquareSmoothPartition (E := Fin n → ℝ) (fun j ↦ (C.chart j).source))


def extendedWeight (i : P.Index) : Chart n → ℂ :=
  (C.chart (P.chart i)).target.indicator (C.weightFunction P i)

omit [∀ x,AddCommGroup (B x)] [∀ x,Module ℂ (B x)] [VectorBundle ℂ (Fin r → ℂ) B] in
theorem weightFunction_zero (i : P.Index) :
    ∀ y ∈ (C.chart (P.chart i)).target, y ∉ C.sobolevCarrier P i → C.weightFunction P i y = 0 := by
  intro y hy hn
  have hs : (C.chart (P.chart i)).symm y ∉ tsupport (P.weight i) :=
    fun h ↦ hn ⟨_,h,(C.chart (P.chart i)).right_inv hy⟩
  rw [weightFunction,image_eq_zero_of_notMem_tsupport hs,Complex.ofReal_zero]

omit [∀ x,AddCommGroup (B x)] [∀ x,Module ℂ (B x)] [VectorBundle ℂ (Fin r → ℂ) B] in
theorem extendedWeight_support (i : P.Index) : tsupport (C.extendedWeight P i) ⊆ C.sobolevCarrier P i :=
  LocalCalculus.indicator_tsupport_subset (C.sobolevCarrier_compact P i).isClosed
    (C.weightFunction_zero P i)

omit [∀ x,AddCommGroup (B x)] [∀ x,Module ℂ (B x)] [VectorBundle ℂ (Fin r → ℂ) B] in
theorem extendedWeight_smooth (i : P.Index) : ContDiff ℝ ∞ (C.extendedWeight P i) :=
  LocalCalculus.contDiff_indicator (C.chart (P.chart i)).open_target
    (C.sobolevCarrier_compact P i).isClosed (C.sobolevCarrier_subset P i)
    (C.weightFunction_smooth P i) (C.weightFunction_zero P i)

omit [∀ x,AddCommGroup (B x)] [∀ x,Module ℂ (B x)] [VectorBundle ℂ (Fin r → ℂ) B] in
theorem extendedWeight_compact (i : P.Index) : HasCompactSupport (C.extendedWeight P i) :=
  LocalCalculus.hasCompactSupport_indicator (C.sobolevCarrier_compact P i) (C.weightFunction_zero P i)

theorem extendedWeight_scaled (i : P.Index) (a : Fin r) (s : C.compatible)
    (d : ℂ) (x : Chart n) :
    C.extendedWeight P i x * C.coordinateValue (d • s) (P.chart i) x a =
      d * C.sobolevCoordinate P s i a x := by
  unfold extendedWeight sobolevCoordinate
  by_cases hx : x ∈ (C.chart (P.chart i)).target
  · rw [indicator_of_mem hx,indicator_of_mem hx,← C.coordinateEvaluation_apply _ _ hx,map_smul,
      C.coordinateEvaluation_apply _ _ hx,Pi.smul_apply,smul_eq_mul]
    change _ = d * (C.weightFunction P i x * C.coordinateValue s (P.chart i) x a)
    ring
  · rw [indicator_of_notMem hx,indicator_of_notMem hx,zero_mul,mul_zero]

end ANNS.SmoothBundle.CoordinateCover
