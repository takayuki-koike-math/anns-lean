module

public import ANNS.ChapterI.ConnectionGaugeTransitive

/-! # I.8.22. Transport of a local connection into any overlapping chart -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1000000
open Set Function Filter Topology Bundle
open scoped Manifold ContDiff Classical

namespace ANNS.SmoothBundle.CoordinateCover

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M]
    {r : ℕ} {B : M → Type*} [∀ x,NormedAddCommGroup (B x)]
    [∀ x,NormedSpace ℝ (B x)] [∀ x,NormedSpace ℂ (B x)] [∀ x,IsScalarTower ℝ ℂ (B x)]
    [TopologicalSpace (TotalSpace (Fin r → ℂ) B)] [FiberBundle (Fin r → ℂ) B]
    [VectorBundle ℂ (Fin r → ℂ) B]
    (C : CoordinateCover (E := E) (r := r) B)

variable [VectorBundle ℝ (Fin r → ℂ) B] [ContMDiffVectorBundle ∞ (Fin r → ℂ) B 𝓘(ℝ,E)]

open ConnectionForms
set_option synthInstance.maxHeartbeats 200000
local notation "G" => C.frameChange C
local notation "R" => C.reverseFrameChange C
local notation "e" => C.mixedTransition C
local notation "Ω" => OneForm E (Fin r → ℂ)
local notation "L₀" => ((Fin r → ℂ) →L[ℂ] (Fin r → ℂ))
local instance matrixGroupInd : NormedAddCommGroup L₀ := inferInstance
local instance matrixRealInd : NormedSpace ℝ L₀ := inferInstance
local instance matrix2GroupInd : NormedAddCommGroup (L₀ →L[ℝ] L₀) := inferInstance
local instance matrix2RealInd : NormedSpace ℝ (L₀ →L[ℝ] L₀) := inferInstance
local instance oneNormInd : NormedAddCommGroup Ω := inferInstance
local instance oneRealInd : NormedSpace ℝ Ω := inferInstance

def inducedMatrix (j k : C.Index) (a : E → Ω) (y : E) : Ω :=
  ((realComposition (Fin r → ℂ)).flip (R j k y)).comp
    (((realComposition (Fin r → ℂ) (G j k y)).comp
      ((a (e j k y)).comp (fderiv ℝ (e j k) y))) - fderiv ℝ (G j k) y)

omit [∀ x,NormedSpace ℝ (B x)] [∀ x,IsScalarTower ℝ ℂ (B x)] [VectorBundle ℝ (Fin r → ℂ) B]
    [ContMDiffVectorBundle ∞ (Fin r → ℂ) B 𝓘(ℝ,E)] in
theorem inducedMatrix_relates (j k : C.Index) (a : E → Ω) {y : E}
    (hy : y ∈ (e j k).source) :
    C.Relates j k y (C.inducedMatrix j k a y) (a (e j k y)) := by
  intro u
  apply ContinuousLinearMap.ext
  intro v
  have hr : R j k y (G j k y v) = v :=
    DFunLike.congr_fun (C.reverse_comp_frameChange C j k hy) v
  change fderiv ℝ (G j k) y u v +
    (G j k y (a (e j k y) (fderiv ℝ (e j k) y u) (R j k y (G j k y v))) -
      fderiv ℝ (G j k) y u (R j k y (G j k y v))) =
    G j k y (a (e j k y) (fderiv ℝ (e j k) y u) v)
  rw [hr,add_sub_cancel]

theorem inducedMatrix_smooth (j k : C.Index) (a : E → Ω) {y : E}
    (hy : y ∈ (e j k).source) (ha : ContDiffOn ℝ ∞ a (C.chart k).target) :
    ContDiffAt ℝ ∞ (C.inducedMatrix j k a) y := by
  have hn := (e j k).open_source.mem_nhds hy
  have ht : ContDiffOn ℝ ∞ (e j k) (e j k).source :=
    SmoothChartLocalLp.transition_smooth _ _ (C.chart_smooth j) (C.chart_smooth k)
  have he := ht.contDiffAt hn
  have hG := (C.frameChange_smooth C j k).contDiffAt hn
  have hR := (C.reverseFrameChange_smooth C j k).contDiffAt hn
  have hA := ha.contDiffAt ((C.chart k).open_target.mem_nhds ((e j k).mapsTo hy).1)
  have de : ContDiffAt ℝ ∞ (fderiv ℝ (e j k)) y := he.fderiv_right (by simp)
  have dg : ContDiffAt ℝ ∞ (fderiv ℝ (G j k)) y := hG.fderiv_right (by simp)
  exact ((realComposition (Fin r → ℂ)).flip.contDiff.contDiffAt.comp y hR).clm_comp
    ((((realComposition (Fin r → ℂ)).contDiff.contDiffAt.comp y hG).clm_comp
      ((hA.comp y he).clm_comp de)).sub dg)

end ANNS.SmoothBundle.CoordinateCover
