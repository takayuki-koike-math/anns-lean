module

public import ANNS.ChapterI.SobolevNullCoordinates
public import ANNS.ChapterI.BundleChartCompactValues

/-! # Recovering unweighted coordinate derivatives on a smaller carrier

On the open set where a square-partition weight is nonzero its inverse
is smooth. Only its restriction to a compact subset enters the estimates.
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


def weightWindow (j : P.Index) : Set (Fin n → ℝ) :=
  (C.chart (P.chart j)).target ∩ (C.chart (P.chart j)).symm ⁻¹' support (P.weight j)

def weightFunction (j : P.Index) (y : Fin n → ℝ) : ℂ :=
  P.weight j ((C.chart (P.chart j)).symm y)

omit [∀ x,AddCommGroup (B x)] [∀ x,Module ℂ (B x)] [VectorBundle ℂ (Fin r → ℂ) B] in
theorem weightWindow_open (j : P.Index) : IsOpen (C.weightWindow P j) :=
  (C.chart (P.chart j)).isOpen_inter_preimage_symm
    (isOpen_ne_fun (P.weight j).property.continuous continuous_const)

omit [∀ x,AddCommGroup (B x)] [∀ x,Module ℂ (B x)] [VectorBundle ℂ (Fin r → ℂ) B] in
theorem weightFunction_smooth (j : P.Index) :
    ContDiffOn ℝ ∞ (C.weightFunction P j) (C.chart (P.chart j)).target := by
  have hw : ContDiffOn ℝ ∞ (fun y ↦ P.weight j ((C.chart (P.chart j)).symm y))
      (C.chart (P.chart j)).target :=
    contMDiffOn_iff_contDiffOn.mp ((P.weight j).property.comp_contMDiffOn
      (contMDiffOn_symm_of_mem_maximalAtlas (C.chart_smooth (P.chart j))))
  exact Complex.ofRealCLM.contDiff.comp_contDiffOn hw

omit [∀ x,AddCommGroup (B x)] [∀ x,Module ℂ (B x)] [VectorBundle ℂ (Fin r → ℂ) B] in
theorem weightFunction_ne (j : P.Index) {x : Fin n → ℝ} (hx : x ∈ C.weightWindow P j) :
    C.weightFunction P j x ≠ 0 := Complex.ofReal_ne_zero.mpr hx.2

theorem null_unweighted {f : ℕ → C.compatible} {k : ℕ}
    (h : Tendsto (fun t ↦ C.sobolevInclusion P k (f t)) atTop (𝓝 0))
    (j : P.Index) (a : Fin r) {K : Set (Fin n → ℝ)} (hK : IsCompact K)
    (hs : K ⊆ C.weightWindow P j) :
    NullJets (C.weightWindow P j) K k (fun t y ↦ C.coordinateValue (f t) (P.chart j) y a) := by
  have ho := C.weightWindow_open P j
  have hc : ContDiffOn ℝ ∞ (fun y ↦ (C.weightFunction P j y)⁻¹) (C.weightWindow P j) :=
    ((C.weightFunction_smooth P j).mono inter_subset_left).inv
      (fun _ hx ↦ C.weightFunction_ne P j hx)
  refine ((C.sobolev_null_words P h j a _ _).mul ho hs hK hc).congr ho hs ?_
  intro t y hy
  dsimp only
  rw [sobolevCoordinate,indicator_of_mem hy.1]
  exact inv_mul_cancel_left₀ (C.weightFunction_ne P j hy) _

end ANNS.SmoothBundle.CoordinateCover
