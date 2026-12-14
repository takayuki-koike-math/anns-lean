module

public import ANNS.ChapterI.BundleDensityKernels
public import Mathlib.Analysis.LocallyConvex.WithSeminorms

/-! # Compact chart integrals are continuous on actual smooth bundle sections

The integral is bounded by a compact coordinate supremum norm. The constant
uses the L1 norm of the actual dual-density coefficient on the chart image of
the weight's support. No global boundedness of the section is required.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 800000
open Set Function Filter Topology TopologicalSpace Bundle MeasureTheory
open scoped Manifold ContDiff

namespace ANNS.SmoothBundle.CoordinateCover

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M]
    {r : ℕ} {B : M → Type*} [∀ x,AddCommGroup (B x)] [∀ x,Module ℂ (B x)]
    [∀ x,TopologicalSpace (B x)] [TopologicalSpace (TotalSpace (Fin r → ℂ) B)]
    [FiberBundle (Fin r → ℂ) B] [VectorBundle ℂ (Fin r → ℂ) B]
    (C : CoordinateCover (E := E) (r := r) B)
    (a : C.Index → E → ((Fin r → ℂ) →L[ℂ] ℂ))
    [LocallyCompactSpace E] [MeasurableSpace E] [BorelSpace E] (μ : Measure E)
    (ha : ∀ j,LocallyIntegrableOn (a j) (C.chart j).target μ)
    (j : C.Index) (w : M → ℝ) (hw : Continuous w) (hws : HasCompactSupport w)
    (hU : tsupport w ⊆ (C.chart j).source)

def weightedKernelIntegralLM : C.compatible →ₗ[ℂ] ℂ where
  toFun f := ∫ y in (C.chart j).target,w ((C.chart j).symm y) • C.kernelValue a f j y ∂μ
  map_add' f g := by
    simp only [C.kernelValue_add,Pi.add_apply,smul_add]
    exact integral_add
      (OrientedAtlasIntegral.chart_weight_integrable μ _ _ (C.kernelValue_locallyIntegrable a μ ha f j) w hw hws hU)
      (OrientedAtlasIntegral.chart_weight_integrable μ _ _ (C.kernelValue_locallyIntegrable a μ ha g j) w hw hws hU)
  map_smul' z f := by
    simp only [C.kernelValue_smul,Pi.smul_apply,smul_comm (w _) z]
    exact integral_smul z _

theorem weightedKernelIntegral_bound :
    ∃ (L : Compacts E) (hL : (L : Set E) ⊆ (C.chart j).target) (c : ℝ),0 ≤ c ∧
      ∀ f : C.compatible,‖C.weightedKernelIntegralLM a μ ha j w hw hws hU f‖ ≤
        c * ‖C.chartCompact j L hL f‖ := by
  let L : Compacts E := ⟨(C.chart j) '' tsupport w,
    hws.image_of_continuousOn ((C.chart j).continuousOn.mono hU)⟩
  have hL : (L : Set E) ⊆ (C.chart j).target := by
    rintro _ ⟨x,hx,rfl⟩
    exact (C.chart j).map_source (hU hx)
  obtain ⟨d,hd⟩ := hw.bounded_above_of_compact_support hws
  let D := max d 0
  have hD : 0 ≤ D := le_max_right _ _
  have hwD (x : M) : ‖w x‖ ≤ D := (hd x).trans (le_max_left _ _)
  have hai : IntegrableOn (a j) L μ := (ha j).integrableOn_compact_subset hL L.isCompact
  refine ⟨L,hL,D*(∫ y in L,‖a j y‖ ∂μ),mul_nonneg hD (integral_nonneg (fun _ ↦ norm_nonneg _)),?_⟩
  intro f
  let N := ‖C.chartCompact j L hL f‖
  have hi := OrientedAtlasIntegral.chart_weight_integrable μ (C.chart j) _
    (C.kernelValue_locallyIntegrable a μ ha f j) w hw hws hU
  change ‖∫ y in (C.chart j).target,w ((C.chart j).symm y) • C.kernelValue a f j y ∂μ‖ ≤ _
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (C.chart j).open_target.measurableSet hL (fun y hy ↦ ?_)]
  · calc
      _ ≤ ∫ y in L,‖w ((C.chart j).symm y) • C.kernelValue a f j y‖ ∂μ := norm_integral_le_integral_norm _
      _ ≤ ∫ y in L,(D*N)*‖a j y‖ ∂μ := by
        apply integral_mono_ae (hi.mono_set hL).norm (hai.norm.const_mul (D*N))
        filter_upwards [ae_restrict_mem L.isCompact.measurableSet] with y hy
        change ‖w ((C.chart j).symm y) • a j y (C.coordinateValue f j y)‖ ≤ _
        calc
          _ ≤ D*(‖a j y‖*N) := by
            rw [norm_smul]
            exact mul_le_mul (hwD _) ((a j y).le_opNorm _ |>.trans
              (mul_le_mul_of_nonneg_left ((C.chartCompact j L hL f).norm_coe_le_norm ⟨y,hy⟩)
                (norm_nonneg _))) (norm_nonneg _) hD
          _ = _ := by ring
      _ = _ := by rw [integral_const_mul]; ring
  · have hz : w ((C.chart j).symm y)=0 := by
      by_contra hn
      exact hy.2 ⟨(C.chart j).symm y,subset_tsupport w hn,(C.chart j).right_inv hy.1⟩
    rw [hz,zero_smul]

def weightedKernelIntegral : C.compatible →L[ℂ] ℂ where
  toLinearMap := C.weightedKernelIntegralLM a μ ha j w hw hws hU
  cont := by
    obtain ⟨L,hL,c,hc,hb⟩ := C.weightedKernelIntegral_bound a μ ha j w hw hws hU
    let R := C.chartCompact j L hL
    let q : Seminorm ℂ C.compatible := c.toNNReal • (normSeminorm ℂ C(L,Fin r → ℂ)).comp R.toLinearMap
    apply (norm_withSeminorms ℂ ℂ).continuous_of_continuous_comp
      (C.weightedKernelIntegralLM a μ ha j w hw hws hU)
    intro _
    apply Seminorm.continuous_of_le (q := q)
    · change Continuous (fun f ↦ (c.toNNReal : ℝ)*‖R f‖)
      have hn : Continuous (norm : C(L,Fin r → ℂ) → ℝ) := @continuous_norm C(L,Fin r → ℂ) inferInstance
      exact continuous_const.mul (hn.comp R.continuous)
    · intro f
      change ‖C.weightedKernelIntegralLM a μ ha j w hw hws hU f‖ ≤ (c.toNNReal : ℝ)*‖R f‖
      rw [Real.coe_toNNReal _ hc]
      exact hb f

theorem weightedKernelIntegral_apply (f : C.compatible) :
    C.weightedKernelIntegral a μ ha j w hw hws hU f=
      ∫ y in (C.chart j).target,w ((C.chart j).symm y) • C.kernelValue a f j y ∂μ := rfl

end ANNS.SmoothBundle.CoordinateCover
