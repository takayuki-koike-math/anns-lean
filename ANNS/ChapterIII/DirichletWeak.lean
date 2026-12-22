module

public import ANNS.ChapterIII.DirichletRules

/-! # ANNS III.2.176. Weak holomorphicity tested against real-valued functions. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 230000
set_option maxRecDepth 5200

open Function Filter Set Metric
open scoped Topology Classical ComplexConjugate
namespace ANNS.ChapterIII.Uniformization

variable {z w a b : ℂ} {U V : Set ℂ} {f g : ℂ → ℂ} {r : ℝ}

open MeasureTheory Complex
open scoped ContDiff ENNReal

namespace Planar

variable {u v : ℂ → ℝ} {h : ℝ → ℝ}

def Weak (U : Set ℂ) (f : ℂ → ℂ) : Prop :=
  ∀ u : ℂ → ℝ, ContDiff ℝ ∞ u → HasCompactSupport u → tsupport u ⊆ U →
    (∫ z, f z * conj (grad u z)) = 0

theorem mul_int (hf : Integrable f) (hc : Continuous g) (hk : HasCompactSupport g) :
    Integrable (fun z => f z * g z) := by
  simpa only [smul_eq_mul,mul_comm] using
    hf.locallyIntegrable.integrable_smul_left_of_hasCompactSupport hc hk

theorem re_test (ho : tsupport g ⊆ U) (hk : HasCompactSupport g)
    (L : ℂ →L[ℝ] ℝ) : HasCompactSupport (L ∘ g) ∧ tsupport (L ∘ g) ⊆ U := by
  have h : support (L ∘ g) ⊆ support g := fun z hz he => hz (by simp [he])
  exact ⟨hk.mono h,(closure_mono h).trans ho⟩

theorem grad_int (hf : Integrable f) (hu : ContDiff ℝ ∞ u) (hk : HasCompactSupport u) :
    Integrable (fun z => f z * conj (grad u z)) := by
  apply mul_int hf (continuous_conj.comp
    (continuous_iff_continuousAt.mpr (fun _ => (cont_grad hu.contDiffAt).continuousAt)))
  refine (show IsCompact (tsupport u) from hk).of_isClosed_subset (isClosed_tsupport _) ?_
  apply closure_minimal _ (isClosed_tsupport u)
  intro z hz
  by_contra h
  have he : u =ᶠ[𝓝 z] fun _ => (0:ℝ) := notMem_tsupport_iff_eventuallyEq.mp h
  exact hz (by simp [grad_congr he,grad_const])

theorem derivative_split (hg : ContDiff ℝ ∞ g) (z : ℂ) :
    fderiv ℝ g z 1 + I * fderiv ℝ g z I =
      conj (grad (reCLM ∘ g) z) + I * conj (grad (imCLM ∘ g) z) := by
  have h := (hg.differentiable (by simp) z).hasFDerivAt
  unfold grad
  rw [(reCLM.hasFDerivAt.comp z h).fderiv,(imCLM.hasFDerivAt.comp z h).fderiv]
  apply Complex.ext <;> simp [encode,add_comm]

theorem Weak.complex (hw : Weak U f) (hf : Integrable f)
    (hg : ContDiff ℝ ∞ g) (hk : HasCompactSupport g) (ho : tsupport g ⊆ U) :
    (∫ z, f z * fderiv ℝ g z 1) + I * (∫ z, f z * fderiv ℝ g z I) = 0 := by
  have h (a : ℂ) : Integrable (fun z => f z * fderiv ℝ g z a) :=
    mul_int hf ((hg.fderiv_right (m:=∞) (by simp)).continuous.clm_apply continuous_const)
      (hk.fderiv_apply ℝ _)
  obtain ⟨hr,he⟩ := re_test ho hk reCLM
  obtain ⟨hi,hi'⟩ := re_test ho hk imCLM
  have ha := reCLM.contDiff.comp hg
  have hb := imCLM.contDiff.comp hg
  rw [← integral_const_mul,← integral_add (h 1) ((h I).const_mul I)]
  have hs := integral_add (grad_int hf ha hr) ((grad_int hf hb hi).const_mul I)
  rw [integral_const_mul,hw _ ha hr he,hw _ hb hi hi',mul_zero,add_zero] at hs
  refine Eq.trans (integral_congr_ae ?_) hs
  filter_upwards with z
  exact (show _ = f z * (fderiv ℝ g z 1 + I * fderiv ℝ g z I) by ring).trans
    (by rw [derivative_split hg]; ring)

end Planar

end ANNS.ChapterIII.Uniformization
