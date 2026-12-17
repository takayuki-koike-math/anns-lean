module

public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Tactic

/-! # ANNS III.1.12(i). Division by the first coordinate using the Appendix integral -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 495000

namespace ANNS.ChapterIII.Defining

open Set Filter Function
open scoped Topology ContDiff Classical

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set E} {ρ σ : E → ℝ} {x : E} {k : ℕ∞}

open Metric MeasureTheory

def segment (z : ℝ × E) (t : ℝ) : ℝ × E := (t * z.1,z.2)

omit [NormedSpace ℝ E] in
theorem segment_ball {r : ℝ} {z : ℝ × E} (hz : z ∈ ball 0 r)
    {t : ℝ} (ht : t ∈ uIcc 0 1) : segment z t ∈ ball 0 r := by
  rw [uIcc_of_le zero_le_one] at ht
  simp only [segment,mem_ball,dist_zero_right,Prod.norm_def,max_lt_iff] at hz ⊢
  exact ⟨lt_of_le_of_lt (by rw [norm_mul,Real.norm_of_nonneg ht.1]
                            exact mul_le_of_le_one_left (norm_nonneg _) ht.2) hz.1,hz.2⟩

theorem segment_deriv (z : ℝ × E) (t : ℝ) :
    HasDerivAt (segment z) (z.1 • ((1:ℝ),(0:E))) t := by
  have h := ((hasDerivAt_id' t).mul_const z.1).hasFDerivAt.prodMk
    (hasFDerivAt_const z.2 t (𝕜 := ℝ))
  unfold segment
  simpa [Prod.smul_mk,smul_eq_mul] using h.hasDerivAt

def integrand (f : ℝ × E → ℝ) (z : ℝ × E) (t : ℝ) : ℝ :=
  fderiv ℝ f (segment z t) (1,0)

def quotient (f : ℝ × E → ℝ) (z : ℝ × E) : ℝ :=
  ∫ t in (0:ℝ)..1, integrand f z t

variable {r : ℝ} {f : ℝ × E → ℝ}

theorem integrand_smooth (hf : ContDiffOn ℝ (↑k + 1) f (ball 0 r)) :
    ContDiffOn ℝ k (integrand f).uncurry (ball 0 r ×ˢ uIcc 0 1) := by
  have hc : ContDiff ℝ k (fun w : (ℝ × E) × ℝ ↦ segment w.1 w.2) :=
    (contDiff_snd.mul contDiff_fst.fst).prodMk contDiff_fst.snd
  have hs := (hf.fderiv_of_isOpen isOpen_ball le_rfl).comp hc.contDiffOn
    (show MapsTo (fun w : (ℝ × E) × ℝ ↦ segment w.1 w.2)
      (ball 0 r ×ˢ uIcc 0 1) (ball 0 r) from fun _ h ↦ segment_ball h.1 h.2)
  exact hs.clm_apply contDiffOn_const

theorem quotient_smooth (hf : ContDiffOn ℝ (↑k + 1) f (ball 0 r)) :
    ContDiffOn ℝ k (quotient f) (ball 0 r) :=
  (integrand_smooth hf).parametric_intervalIntegral isOpen_ball

theorem quotient_identity (hf : ContDiffOn ℝ (↑k + 1) f (ball 0 r))
    {z : ℝ × E} (hz : z ∈ ball 0 r) :
    f z - f (0,z.2) = quotient f z * z.1 := by
  have hd (t : ℝ) (ht : t ∈ uIcc 0 1) :
      HasDerivAt (f ∘ segment z) (integrand f z t * z.1) t := by
    have h := (hf.contDiffAt (isOpen_ball.mem_nhds (segment_ball hz ht))).differentiableAt
      (by simp)
    have he := h.hasFDerivAt.comp_hasDerivAt t (segment_deriv z t)
    rwa [map_smul,smul_eq_mul,mul_comm] at he
  have hc : ContinuousOn (integrand f z) (uIcc 0 1) :=
    (integrand_smooth hf).continuousOn.comp (continuousOn_const.prodMk continuousOn_id)
      (fun _ ht ↦ ⟨hz,ht⟩)
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (hc.mul continuousOn_const).intervalIntegrable
  rw [intervalIntegral.integral_mul_const] at he
  simpa [quotient,segment] using he.symm

end ANNS.ChapterIII.Defining
