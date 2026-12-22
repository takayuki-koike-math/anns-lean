module

public import ANNS.ChapterIII.NemirovskiDeterminant
public import ANNS.ChapterIII.SmoothComplexHessian

/-! # ANNS III.2.191. Smooth division of the tangential Levi density at a Levi-flat regular boundary. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1680000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Nemirovski

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 4600
open ComplexTangent Hypersurface Defining OneOne Wirtinger Levi Jet
open Plurisubharmonic Plurisubharmonic.Strict Plurisubharmonic.Chain
open Filter Set Function
open scoped Real Topology ContDiff ComplexOrder ComplexConjugate Matrix
variable {f g : H 2 → ℝ} {x y : H 2} {M U : Set (H 2)} {q : ℝ → ℝ} {s t : ℝ}

theorem monge_smooth (hf : ContDiffAt ℝ ∞ f x) : ContDiffAt ℝ ∞ (monge f) x := by
  have h := hessian_smooth hf
  have d : ContDiffAt ℝ ∞ (fun y => (matrix f y).det) x := by
    simp only [Matrix.det_fin_two]
    exact ((h 0 0).mul (h 1 1)).sub ((h 0 1).mul (h 1 0))
  exact Complex.reCLM.contDiff.contDiffAt.comp x d

theorem monge_exp (hf : ContDiffAt ℝ 2 f x) :
    monge (Real.exp ∘ f) x = (Real.exp (f x))^2 * (monge f x + tangential f x) := by
  rw [monge_chain hf Real.contDiff_exp.contDiffAt,Real.deriv_exp,Real.deriv_exp]
  ring

theorem tangential_exp (hf : ContDiffAt ℝ 2 f x) :
    tangential f x = monge (Real.exp ∘ f) x / Real.exp (f x)^2 - monge f x := by
  rw [monge_exp hf,mul_div_cancel_left₀ _ (pow_ne_zero 2 (Real.exp_pos _).ne')]
  ring

theorem tangential_smooth (hf : Near ⊤ f x) : ContDiffAt ℝ ∞ (tangential f) x := by
  have hy : ContDiffAt ℝ ∞ f x := hf.self_of_nhds
  have h := (monge_smooth (Real.contDiff_exp.contDiffAt.comp x hy)).div
    (hy.exp.pow 2) (pow_ne_zero 2 (Real.exp_pos _).ne')
  apply (h.sub (monge_smooth hy)).congr_of_eventuallyEq
  filter_upwards [hf] with y h
  exact tangential_exp ((show ContDiffAt ℝ ∞ f y from h).of_le (by simp))

theorem tangential_zero (hf : Defines M ⊤ f x) (h : LeviFlat M) :
    tangential f x = 0 := by
  obtain ⟨g,hg,hg'⟩ := h x hf.mem
  exact tangential_flat (smooth_defines hf).regularity.self_of_nhds
    ((remark_1_13 hg (smooth_defines hf)).1.mpr hg')

theorem tangential_divide (hf : Defines M ⊤ f x) (h : LeviFlat M) :
    ∃ a : H 2 → ℝ, Near ⊤ a x ∧ ∀ᶠ y in 𝓝 x, tangential f y = a y * f y := by
  apply Defining.divide (k := ⊤) _ _ hf.zero hf.regular
  · filter_upwards [hf.near (by simp),hf.zeroSet] with y hy he
    exact fun e => tangential_zero (hy (he.mpr e)) h
  · simpa using hf.regularity
  · have d : Near ⊤ (tangential f) x := by
      filter_upwards [hf.regularity.eventually_nhds] with y hy
      exact tangential_smooth hy
    simpa using d

end ANNS.ChapterIII.Nemirovski
