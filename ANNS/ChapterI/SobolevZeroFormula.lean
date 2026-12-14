module

public import ANNS.ChapterI.SobolevMetricCoordinates
public import ANNS.ChapterI.LocalL2SobolevNorm

/-! # The order-zero Sobolev norm is the actual localized integral -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
open Set Function Filter Topology Bundle MeasureTheory
open scoped ContDiff Manifold Classical

namespace ANNS.SmoothBundle.CoordinateCover
open ANNS.SmoothFields ANNS.SmoothPartials

variable {n r : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Fin n → ℝ) M]
    {B : M → Type*} [∀ x,NormedAddCommGroup (B x)] [∀ x,NormedSpace ℂ (B x)]
    [TopologicalSpace (TotalSpace (Fin r → ℂ) B)]
    [FiberBundle (Fin r → ℂ) B] [VectorBundle ℂ (Fin r → ℂ) B]
    (C : CoordinateCover (E := Fin n → ℝ) (r := r) B)
    (P : SquareSmoothPartition (E := Fin n → ℝ) (fun j ↦ (C.chart j).source))

theorem sobolev_norm_zero_sq (f : C.compatible) :
    ‖C.sobolevInclusion P 0 f‖^2=∑ i : P.Index,∑ a : Fin r,
      ∫ y : Fin n → ℝ,‖C.sobolevCoordinate P f i a y‖^2 := by
  rw [C.sobolev_norm_sq P 0]
  rw [← Fintype.sum_prod_type (fun z : P.Index × Fin r ↦ ∫ y,‖C.sobolevCoordinate P f z.1 z.2 y‖^2)]
  symm
  apply Fintype.sum_equiv (C.sobolevZeroIndexEquiv P).symm
  intro z
  have hp : coordinatePartial (Pi.basisFun ℝ (Fin n)) (zeroIndex n)
      (C.sobolevCoordinate P f z.1 z.2)=C.sobolevCoordinate P f z.1 z.2 :=
    partial_zero (Pi.basisFun ℝ (Fin n)) (C.sobolevCoordinateLM P z.1 z.2 f)
  change (∫ y,‖C.sobolevCoordinate P f z.1 z.2 y‖^2)=
    ∫ y,‖coordinatePartial (Pi.basisFun ℝ (Fin n)) (zeroIndex n)
      (C.sobolevCoordinate P f z.1 z.2) y‖^2
  rw [hp]

def sobolevCoordinateEnergy (f : C.compatible) (i : P.Index) : ℝ :=
  ∫ y in C.sobolevCarrier P i,∑ a : Fin r,‖C.sobolevCoordinate P f i a y‖^2

theorem sobolevCoordinateEnergy_nonneg (f : C.compatible) (i : P.Index) :
    0 ≤ C.sobolevCoordinateEnergy P f i :=
  integral_nonneg (fun _ ↦ Finset.sum_nonneg (fun _ _ ↦ sq_nonneg _))

theorem sobolevCoordinateEnergy_eq (f : C.compatible) (i : P.Index) :
    C.sobolevCoordinateEnergy P f i=∑ a : Fin r,∫ y,‖C.sobolevCoordinate P f i a y‖^2 := by
  have hi : ∀ a : Fin r,IntegrableOn (fun y ↦ ‖C.sobolevCoordinate P f i a y‖^2)
      (C.sobolevCarrier P i) := fun a ↦
    (((C.sobolevCoordinate_smooth P f i a).continuous.norm.pow 2).continuousOn).integrableOn_compact
      (C.sobolevCarrier_compact P i)
  rw [sobolevCoordinateEnergy,integral_finsetSum _ (fun a _ ↦ hi a)]
  apply Finset.sum_congr rfl
  intro a _
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro y hy
  rw [C.sobolevCoordinate_zero_outside_carrier P f i a hy,norm_zero,zero_pow (by decide : 2 ≠ 0)]

theorem sobolev_norm_zero_sq_energy (f : C.compatible) :
    ‖C.sobolevInclusion P 0 f‖^2=∑ i : P.Index,C.sobolevCoordinateEnergy P f i := by
  rw [C.sobolev_norm_zero_sq P f]
  exact Finset.sum_congr rfl (fun i _ ↦ (C.sobolevCoordinateEnergy_eq P f i).symm)

end ANNS.SmoothBundle.CoordinateCover
