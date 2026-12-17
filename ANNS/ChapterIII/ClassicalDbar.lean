module

public import ANNS.ChapterI.LocalWeakDbarProduct
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-! # ANNS III.1.18. The classical and weak d-bar operators agree locally -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 525000

namespace ANNS.ChapterIII.CauchyRiemann

open Filter Set Metric
open scoped Topology NNReal Classical

open MeasureTheory LineDeriv WeakWirtinger LocalWeakWirtinger
open scoped ContDiff SchwartzMap

variable {n : ℕ} {D : Set (Space n)} {f g : Space n → ℂ}

theorem continuous_local (hD : IsOpen D) (hf : ContinuousOn f D) :
    LocalLp.On f 2 volume D := by
  apply (LocalLp.on_iff_nhds hD).mpr
  intro x hx
  obtain ⟨r,hr,hs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hD.mem_nhds hx)
  refine ⟨closedBall x r,closedBall_mem_nhds x hr,?_⟩
  have _ : IsFiniteMeasure (volume.restrict (closedBall x r)) :=
    isFiniteMeasure_restrict.mpr (isCompact_closedBall x r).measure_lt_top.ne
  obtain ⟨M,hM⟩ := (isCompact_closedBall x r).exists_bound_of_continuousOn (hf.mono hs)
  exact MemLp.of_bound ((hf.mono hs).aestronglyMeasurable measurableSet_closedBall) M
    (by filter_upwards [ae_restrict_mem measurableSet_closedBall] with y hy using hM y hy)

theorem integral_line_zero (v : Space n) (φ : 𝓢(Space n,ℂ)) :
    ∫ x, lineDerivOp v φ x = 0 := by
  have hi : Integrable (fun x ↦ fderiv ℝ φ x v * (1:ℂ)) volume := by
    simp only [mul_one,← SchwartzMap.lineDerivOp_apply_eq_fderiv]
    exact (lineDerivOp v φ).integrable (μ := volume)
  have he := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (μ := volume) (f := φ) (g := fun _ ↦ (1:ℂ)) (v := v) hi
    (by simp) (by simpa only [mul_one] using φ.integrable (μ := volume))
    (fun x _ ↦ φ.differentiable x) (fun _ _ ↦ differentiableAt_const _)
  simp only [SchwartzMap.lineDerivOp_apply_eq_fderiv]
  simpa using he.symm

theorem weak_one (j : Fin n) : HasDbarOn D (fun _ ↦ (1:ℂ)) (fun _ ↦ 0) j := by
  intro φ _ _
  have hi := ((lineDerivOp (imagDirection j) φ).integrable (μ := volume)).const_mul Complex.I
  simp only [mul_zero,integral_zero,smul_eq_mul,mul_one,WirtingerEnergy.dbar,
    smul_apply,add_apply]
  rw [integral_const_mul,integral_add (lineDerivOp (realDirection j) φ).integrable hi,
    integral_const_mul,integral_line_zero,integral_line_zero]
  ring

theorem weak_classical (hD : IsOpen D) (hf : ContDiffOn ℝ ∞ f D) (j : Fin n) :
    HasDbarOn D f (LocalConvolution.dbar j f) j := by
  have h1 := (weak_one (D := D) j).mul hD hf
    (continuous_local hD continuousOn_const) (continuous_local hD continuousOn_const)
  simpa only [mul_one,mul_zero,add_zero] using h1

end ANNS.ChapterIII.CauchyRiemann
