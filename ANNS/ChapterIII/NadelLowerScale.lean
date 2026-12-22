module

public import ANNS.ChapterIII.NadelChartCurvature
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

/-! # ANNS III.2.134. A positive continuous lower bound relative to any Hermitian base metric -/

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
open HodgeVolume Atlas Atlas.Pure
open OneOne Bidegree.FiberHodge
open scoped ComplexOrder
open Matrix
variable {b : A.Pure n} (g : Fundamental.Metric b)
    {d : OpenPartialHomeomorph X (H n)} (hd : A.Admits ⟨n,d⟩)
    (hs : ∀ y,y ∈ d.source) (e : P.Frame ⊤)

open scoped MatrixOrder Matrix.Norms.L2Operator

def scale (M : OneOne.Mat n) : ℝ := (1 + ‖M‖)⁻¹

theorem scale_pos (M : OneOne.Mat n) : 0 < scale M := by
  unfold scale
  positivity

theorem scale_le (M : OneOne.Mat n) (hm : M.PosSemidef) :
    ((1 : OneOne.Mat n) - (scale M : ℂ) • M).PosSemidef := by
  have h : 0 ≤ (scale M : ℂ) • M := (hm.smul
    (Complex.nonneg_iff.mpr ⟨(scale_pos M).le,rfl⟩ : (0:ℂ) ≤ (scale M : ℂ))).nonneg
  apply Matrix.nonneg_iff_posSemidef.mp
  apply sub_nonneg.mpr
  apply (CStarAlgebra.norm_le_one_iff_of_nonneg _ h).mp
  rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (scale_pos M),scale]
  exact (inv_mul_le_iff₀ (by positivity : 0 < 1 + ‖M‖)).mpr (by linarith)

def lowerScale (d : OpenPartialHomeomorph X (H n)) (y : X) := scale (baseEntries g d (d y))

theorem lowerScale_pos (d : OpenPartialHomeomorph X (H n)) (y : X) :
    0 < lowerScale g d y := scale_pos _

include hd hs in
theorem lowerScale_continuous : Continuous (lowerScale g d) := by
  have hm : Continuous fun y ↦ baseEntries g d (d y) := by
    refine continuous_matrix fun i j ↦ continuous_iff_continuousAt.mpr fun y ↦ ?_
    exact ((baseEntries_valid g hd (d.map_source (hs y))).2 i j).continuousAt.comp
      (d.continuousAt (hs y))
  exact (continuous_const.add hm.norm).inv₀ (fun y ↦ ne_of_gt (add_pos_of_pos_of_nonneg one_pos (norm_nonneg _)))

include hd in
theorem lowerScale_bound {z : H n} (hz : z ∈ d.target) :
    ((1 : OneOne.Mat n) - (lowerScale g d (d.symm z) : ℂ) • baseEntries g d z).PosSemidef := by
  rw [lowerScale,d.right_inv hz]
  exact scale_le _ (baseEntries_valid g hd hz).1.posSemidef

end Multiplier

end ANNS.ChapterIII.ComplexGeometry
