module

public import ANNS.ChapterIII.DistributionSmoothing

/-! # ANNS III.2.118. Weak convergence of local regularizations and the second smoothing limit -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 210000

namespace ANNS.ChapterIII.LocalDolbeault

open MeasureTheory Metric TopologicalSpace Function Filter Set ComplexTangent Bidegree
open scoped Topology ContDiff Convolution ComplexConjugate Classical TensorProduct
open OneOne Wirtinger

variable {n p q : ℕ} {Ω U V : Opens (H n)}
    {x y z : H n} {f g : H n → ℂ} {i j : Fin n}

namespace Regularization
open Plurisubharmonic Plurisubharmonic.Mollifier Plurisubharmonic.Representation

set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 260000

variable (T : Current Ω) (χ : Test Ω) {s t r : ℝ} {g : H n → ℝ}

theorem commute_integral (hs : 0 < s) (hg : ContDiff ℝ ∞ g) (hk : HasCompactSupport g) :
    (∫ x,regularized T χ s x * g x) = smooth s (shifted T χ hg) 0 := by
  have hl : Integrable (fun x ↦ g x • pairing T χ (probe χ s x)) :=
    (hg.continuous.smul ((pairing T χ).continuous.comp
      (probe_continuous χ s))).integrable_of_hasCompactSupport hk.smul_right
  have hr : Integrable (fun x ↦ weight s x • pairing T χ (translate χ hg x)) :=
    ((weight_continuous s).smul ((pairing T χ).continuous.comp
      (translate_continuous χ hg))).integrable_of_hasCompactSupport (weight_compact hs).smul_right
  have e := congrArg Complex.reCLM (interchange T χ hs hg hk)
  rw [← Complex.reCLM.integral_comp_comm hl,← Complex.reCLM.integral_comp_comm hr] at e
  rw [smooth_integral]
  refine Eq.trans ?_ (e.trans ?_)
  · apply integral_congr_ae
    filter_upwards with x
    rw [map_smul,mul_comm,smul_eq_mul]
    rfl
  apply integral_congr_ae
  filter_upwards with x
  rw [map_smul,smul_eq_mul,zero_sub]
  rfl

theorem weak_limit (hg : ContDiff ℝ ∞ g) (hk : HasCompactSupport g) :
    Tendsto (fun s ↦ ∫ x,regularized T χ s x * g x) (𝓝[>] 0)
      (𝓝 ((pairing T χ (mult χ (fun z ↦ (g z : ℂ)) (Complex.ofRealCLM.contDiff.comp hg))).re)) := by
  have he : translate χ hg 0 = mult χ (fun z ↦ (g z : ℂ))
      (Complex.ofRealCLM.contDiff.comp hg) := by
    apply ContDiffMapSupportedIn.ext
    intro z
    simp only [translate,mult_apply,sub_zero]
  have hc := shifted_continuous T χ hg
  have h := tendsto_at (x := 0) hc.aestronglyMeasurable hc.continuousAt
  unfold shifted at h
  rw [he] at h
  exact h.congr' (eventually_mem_nhdsWithin.mono fun _ hs ↦ (commute_integral T χ hs hg hk).symm)

theorem two_limits (ht : 0 < t) (x : H n) :
    Tendsto (fun s ↦ smooth t (regularized T χ s) x) (𝓝[>] 0)
      (𝓝 (regularized T χ t x)) := by
  have h := weak_limit T χ (reflect_smooth (rho_smooth t) x)
    ((isCompact_closedBall x t).of_isClosed_subset (isClosed_tsupport _) (reflect_support x ht))
  refine h.congr (fun s ↦ ?_)
  rw [smooth_integral]
  exact integral_congr_ae (Eventually.of_forall fun z ↦ mul_comm _ _)

end Regularization

end ANNS.ChapterIII.LocalDolbeault
