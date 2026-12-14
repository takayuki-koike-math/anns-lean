module

public import ANNS.ChapterI.MetricBundleFrames
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-! # I.8.5. Convexity, frame invariance and bounded metric unit balls -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
open Set Function TopologicalSpace Filter Topology
open scoped ContDiff Manifold

namespace ANNS.OrthogonalSplitting

open Bundle
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 65536

variable {X : Type*} [TopologicalSpace X]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {V : X → Type*} [∀ x,AddCommGroup (V x)] [∀ x,TopologicalSpace (V x)]
    [∀ x,Module ℝ (V x)] [TopologicalSpace (TotalSpace F V)]
    [FiberBundle F V] [VectorBundle ℝ F V]
    [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]

open Bornology _root_.Metric

omit [TopologicalSpace X] in
theorem good_convex (x : X) : Convex ℝ {g : Bilinear V x | Good g} := by
  intro g hg h hh a b ha hb hs
  change Good g at hg
  change Good h at hh
  constructor
  · intro u v
    simp only [add_apply,smul_apply,hg.1 u v,hh.1 u v]
  · intro u hu
    have hp := hg.2 _ hu
    have hq := hh.2 _ hu
    change 0<a*g u u+b*h u u
    rcases ha.eq_or_lt with he|he
    · subst a
      simpa [show b=1 by simpa using hs] using hq
    · exact add_pos_of_pos_of_nonneg (mul_pos he hp) (mul_nonneg hb hq.le)

theorem good_of_frame {g : (x : X) → Bilinear V x} {p x : X}
    (hx : x ∈ (trivializationAt F V p).baseSet) (hp : Positive (matrixAt F g p x)) : Good (g x) := by
  let T := (trivializationAt F V p).continuousLinearMapAt ℝ x
  have he (u v : V x) : matrixAt F g p x (T u) (T v)=g x u v := by
    rw [matrixAt_eval g hx]
    simp only [T,(trivializationAt F V p).symmL_continuousLinearMapAt hx]
  constructor
  · intro u v
    rw [← he,← he v u];exact hp.1 _ _
  · intro v hv
    rw [← he]
    apply hp.2
    intro hh
    apply hv
    rw [← (trivializationAt F V p).symmL_continuousLinearMapAt (R:=ℝ) hx v]
    change (trivializationAt F V p).symmL ℝ x (T v)=0
    rw [hh,map_zero]

variable [FiniteDimensional ℝ F]

theorem positive_exists (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] : ∃ g : Form F,Positive g := by
  let e : F ≃L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ F)) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp)
  refine ⟨(innerSL ℝ).bilinearComp e.toContinuousLinearMap e.toContinuousLinearMap,
    fun v w ↦ real_inner_comm (e w) (e v),fun v hv ↦ ?_⟩
  exact real_inner_self_pos.mpr (e.map_ne_zero_iff.mpr hv)

theorem metric_unit_bounded {g : Form F} (hg : Positive g) :
    IsVonNBounded ℝ {v : F | g v v < 1} := by
  have hc : Continuous (fun v : F ↦ g v v) := g.continuous.clm_apply continuous_id
  obtain ⟨r,hr,hl⟩ := (isCompact_sphere (0:F) 1).exists_forall_le' hc.continuousOn
    (a:=0) (fun v hv ↦ hg.2 v (by rintro rfl;simp at hv))
  rw [NormedSpace.isVonNBounded_iff]
  apply (isBounded_closedBall (x:=(0:F)) (r:=Real.sqrt (1/r))).subset
  intro v hv
  rw [mem_closedBall,dist_zero_right]
  by_cases h : v=0
  · simp [h]
  have hp := norm_pos_iff.mpr h
  have hm : ‖v‖⁻¹ • v ∈ sphere (0:F) 1 := by
    rw [mem_sphere,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp),
      inv_mul_cancel₀ hp.ne']
  have hh := hl _ hm
  apply Real.le_sqrt_of_sq_le
  rw [le_div_iff₀ hr]
  apply le_trans _ (show g v v < 1 from hv).le
  calc
    _ ≤ ‖v‖^2*g (‖v‖⁻¹ • v) (‖v‖⁻¹ • v) := mul_le_mul_of_nonneg_left hh (sq_nonneg _)
    _ = _ := by
      simp only [map_smul,smul_apply,smul_eq_mul]
      field_simp

theorem bundle_unit_bounded {g : (x : X) → Bilinear V x}
    (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
    {x : X} (hg : Good (g x)) : IsVonNBounded ℝ {v : V x | g x v v < 1} := by
  let T := trivializationAt F V x
  have hx := FiberBundle.mem_baseSet_trivializationAt F V x
  have hu := (metric_unit_bounded (matrixAt_positive hg hx)).image (T.symmL ℝ x)
  have he : T.symmL ℝ x '' {v : F | matrixAt F g x x v v < 1}={v : V x | g x v v < 1} := by
    ext v
    constructor
    · rintro ⟨w,hw,rfl⟩
      change matrixAt F g x x w w < 1 at hw
      rw [matrixAt_eval g hx] at hw
      exact hw
    · intro hv
      refine ⟨T.continuousLinearMapAt ℝ x v,?_,T.symmL_continuousLinearMapAt hx _⟩
      change matrixAt F g x x _ _ < 1
      rw [matrixAt_eval g hx,T.symmL_continuousLinearMapAt hx]
      exact hv
  rwa [he] at hu

end ANNS.OrthogonalSplitting
