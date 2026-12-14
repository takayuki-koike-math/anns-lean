module

public import ANNS.ChapterI.CircleSobolevIdentification

/-! # Actual finite smoothness and C^l bounds for circle Sobolev sections

The regularity statement is in the manifold charts, in addition to the
ordinary periodic derivatives. The sum of the sup norms of those actual
derivatives is bounded by the original chart Sobolev norm.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 120000
open Set Function Filter Topology Bundle MeasureTheory
open scoped ContDiff Manifold Classical

namespace ANNS.AdditiveCovering

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [AddCommGroup M] [TopologicalSpace M] (C : AdditiveCovering E M)

theorem contMDiff_nat_iff_lift {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (n : ℕ) {f : M → F} : letI := C.chartedSpace
    ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,F) n f ↔ ContDiff ℝ n (f ∘ C.projection) := by
  let := C.chartedSpace
  let := C.isManifold
  constructor
  · intro h
    exact (h.comp (C.projection_contMDiff.of_le (by simp))).contDiff
  · intro h x
    have hx := C.mem_chart_source x
    have hc := (contMDiffAt_of_mem_maximalAtlas (C.liftChart_mem_maximalAtlas (C.representative x)) hx).of_le
      (show (n : ℕ∞ω) ≤ ∞ by simp)
    have hs := h.contMDiff.contMDiffAt.comp x hc
    apply hs.congr_of_eventuallyEq
    filter_upwards [(C.chart x).open_source.mem_nhds hx] with y hy
    have he := (C.chart x).left_inv hy
    rw [show ⇑(C.chart x).symm=⇑C.projection from C.liftChart_symm _] at he
    exact congrArg f he.symm

end ANNS.AdditiveCovering

namespace ANNS.CircleStandard
open CircleSobolev

theorem contMDiff_nat_iff_periodic_lift (T : ℝ) [Fact (0<T)] {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (n : ℕ) {f : AddCircle T → F} :
    ContMDiff 𝓘(ℝ,Fin 1 → ℝ) 𝓘(ℝ,F) n f ↔
      ContDiff ℝ n (fun t : ℝ ↦ f (t : AddCircle T)) := by
  rw [(covering T).contMDiff_nat_iff_lift]
  constructor
  · intro h
    exact h.comp coordinate.symm.contDiff
  · intro h
    exact h.comp coordinate.contDiff

local instance : Fact (0 < 2*Real.pi) := ⟨circle_period_pos⟩

variable (C : SmoothBundle.CoordinateCover (E := Fin 1 → ℝ) (r := 1) (LineBundle (2*Real.pi)))
    (P : SquareSmoothPartition (E := Fin 1 → ℝ) (fun j ↦ (C.chart j).source))

def sobolevContinuousDerivative {k m : ℕ} (hmk : m < k) :
    C.SobolevSpace P k →L[ℂ] C(AddCircle (2*Real.pi),ℂ) :=
  (continuousDerivative hmk).comp (sobolevFourierEquiv C P k).toContinuousLinearMap

theorem sobolevRepresentative_iteratedDeriv {k : ℕ} (hk : 0 < k) (u : C.SobolevSpace P k)
    (m : ℕ) (hmk : m < k) :
    iteratedDeriv m (fun t : ℝ ↦ sobolevContinuousRepresentative C P hk u (t : AddCircle (2*Real.pi)))=
      (fun t : ℝ ↦ sobolevContinuousDerivative C P hmk u (t : AddCircle (2*Real.pi))) :=
  thetaRepresentative_iteratedDeriv hk (sobolevFourierEquiv C P k u) m hmk

theorem sobolevRepresentative_contMDiff {k l : ℕ} (hlk : l < k) (u : C.SobolevSpace P k) :
    ContMDiff 𝓘(ℝ,Fin 1 → ℝ) 𝓘(ℝ,ℂ) l
      (sobolevContinuousRepresentative C P (lt_of_le_of_lt (Nat.zero_le l) hlk) u) :=
  (contMDiff_nat_iff_periodic_lift (2*Real.pi) l).mpr (sobolev_theta_contDiff C P hlk u)

theorem sobolevCl_bound {k l : ℕ} (hlk : l < k) :
    ∃ c : ℝ,0 < c ∧ ∀ u : C.SobolevSpace P k,
      (∑ m : Fin (l+1),‖sobolevContinuousDerivative C P (Nat.le_of_lt_succ m.isLt |>.trans_lt hlk) u‖) ≤ c*‖u‖ := by
  obtain ⟨c,hc,hb⟩ := circle_embedding_bound hlk
  let e := (sobolevFourierEquiv C P k).toContinuousLinearMap
  refine ⟨c*(‖e‖+1),by positivity,fun u ↦ ?_⟩
  change (∑ m : Fin (l+1),‖continuousDerivative (Nat.le_of_lt_succ m.isLt |>.trans_lt hlk) (e u)‖) ≤ _
  calc
    _ ≤ c*‖e u‖ := hb (e u)
    _ ≤ c*(‖e‖*‖u‖) := mul_le_mul_of_nonneg_left (e.le_opNorm u) hc.le
    _ ≤ c*((‖e‖+1)*‖u‖) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)) hc.le
    _ = _ := by ring

end ANNS.CircleStandard
