module

public import ANNS.ChapterIII.ComplexifyRadius
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars

/-! # ANNS III.2.57. Extending a real analytic germ and identifying its real differential -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

namespace ANNS.ChapterIII.Gradient

open ComplexTangent Filter Set
open scoped Topology NNReal Classical

variable {n m k : ℕ}

namespace Complexification

variable {f : R n → ℝ} {F : H n → ℂ} {a : R n}

theorem extend (h : AnalyticAt ℝ f a) :
    ∃ F : H n → ℂ, AnalyticAt ℂ F (includeReal n a) ∧
      ∀ᶠ x in 𝓝 a, F (includeReal n x) = (f x : ℂ) := by
  obtain ⟨p,hp⟩ := h
  have hs := (series p).hasFPowerSeriesOnBall (positive_radius p hp.radius_pos)
  refine ⟨fun z ↦ (series p).sum (z - includeReal n a),?_,?_⟩
  · have ha : AnalyticAt ℂ (series p).sum (includeReal n a - includeReal n a) := by
      rw [sub_self]
      exact hs.analyticAt
    exact ha.comp (f := fun z ↦ z - includeReal n a) (analyticAt_id.sub analyticAt_const)
  filter_upwards [hp.eventually_hasSum_sub] with x hx
  rw [← map_sub]
  have hc := Complex.ofRealCLM.hasSum hx
  have he : (fun j ↦ series p j (fun _ ↦ includeReal n (x-a))) =
      (fun j ↦ Complex.ofRealCLM (p j (fun _ ↦ x-a))) := by
    funext j
    exact restrict_term (p j) (fun _ ↦ x-a)
  exact (he.symm ▸ hc : HasSum (fun j ↦ series p j (fun _ ↦ includeReal n (x-a)))
    (Complex.ofRealCLM (f x))).tsum_eq

theorem real_derivative (hf : AnalyticAt ℝ f a) (hF : AnalyticAt ℂ F (includeReal n a))
    (he : ∀ᶠ x in 𝓝 a, F (includeReal n x) = (f x : ℂ)) (v : R n) :
    fderiv ℂ F (includeReal n a) (includeReal n v) = (fderiv ℝ f a v : ℂ) := by
  have hl := (hF.differentiableAt.hasFDerivAt.restrictScalars ℝ).comp a
    (includeReal n).hasFDerivAt
  have hr := Complex.ofRealCLM.hasFDerivAt.comp a hf.differentiableAt.hasFDerivAt
  exact DFunLike.congr_fun (hl.unique (hr.congr_of_eventuallyEq he)) v

end Complexification

end ANNS.ChapterIII.Gradient
