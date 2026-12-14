module

public import ANNS.ChapterI.RadialPlane

/-! # Distributional integration by parts with only local smoothness on the test support
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 200000
open Set Function Topology Filter
open scoped Classical

namespace ANNS.OneVariable

open InnerProductSpace MeasureTheory Real Metric
open scoped Topology ContDiff Laplacian
variable {U : Set ℂ} {u : ℂ → WithBot ℝ} {v : ℂ → ℝ} {c z w : ℂ} {r b R : ℝ}

namespace Radial
variable {a d t : ℝ}

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : ℂ → E} {g : ℂ → ℝ}

theorem int_on_support {K : Set ℂ} (hK : IsCompact K) (hg : IntegrableOn g K)
    (hφ : Continuous φ) (hs : tsupport φ ⊆ K) : Integrable (fun x ↦ g x • φ x) := by
  refine (integrableOn_iff_integrable_of_support_subset ?_).mp (hg.smul_continuousOn
    hφ.continuousOn hK)
  exact (support_smul_subset_right _ _).trans ((subset_tsupport φ).trans hs)

theorem smooth_at_D (h : ContDiffAt ℝ ∞ g z) (e : ℂ) : ContDiffAt ℝ ∞ (D e g) z :=
  (h.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const

theorem derivative_moving (hφ : ContDiff ℝ ∞ φ) (hK : HasCompactSupport φ)
    (hg : ∀ z ∈ tsupport φ,ContDiffAt ℝ ∞ g z) (e : ℂ) :
    (∫ x,g x • D e φ x) = - ∫ x,D e g x • φ x := by
  have hi := (show ContinuousOn g (tsupport φ) from
    fun z hz ↦ (hg z hz).continuousAt.continuousWithinAt).integrableOn_compact (μ := volume) hK
  have hj := (show ContinuousOn (D e g) (tsupport φ) from
    fun z hz ↦ (smooth_at_D (hg z hz) e).continuousAt.continuousWithinAt).integrableOn_compact (μ := volume) hK
  exact integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable
    (int_on_support hK hj hφ.continuous Subset.rfl)
    (int_on_support hK hi (D_smooth hφ e).continuous (tsupport_D _ _))
    (int_on_support hK hi hφ.continuous Subset.rfl)
    (fun x hx ↦ (hg x hx).differentiableAt (by simp))
    (fun x _ ↦ hφ.differentiable (by simp) x)

theorem second_moving (hφ : ContDiff ℝ ∞ φ) (hK : HasCompactSupport φ)
    (hg : ∀ z ∈ tsupport φ,ContDiffAt ℝ ∞ g z) (e : ℂ) :
    (∫ x,g x • D e (D e φ) x) = ∫ x,D e (D e g) x • φ x := by
  rw [derivative_moving (D_smooth hφ e) (hK.fderiv_apply ℝ e)
    (fun z hz ↦ hg z (tsupport_D _ _ hz)),
    derivative_moving hφ hK (fun z hz ↦ smooth_at_D (hg z hz) e),neg_neg]

theorem lap_moving (hφ : ContDiff ℝ ∞ φ) (hK : HasCompactSupport φ)
    (hg : ∀ z ∈ tsupport φ,ContDiffAt ℝ ∞ g z) :
    (∫ x,g x • Δ φ x) = ∫ x,Δ g x • φ x := by
  have hi := (show ContinuousOn g (tsupport φ) from
    fun z hz ↦ (hg z hz).continuousAt.continuousWithinAt).integrableOn_compact (μ := volume) hK
  have h1 (e : ℂ) : Integrable (fun x ↦ g x • D e (D e φ) x) :=
    int_on_support hK hi (D_smooth (D_smooth hφ e) e).continuous
      ((tsupport_D _ _).trans (tsupport_D _ _))
  have h2 (e : ℂ) : Integrable (fun x ↦ D e (D e g) x • φ x) :=
    int_on_support hK ((show ContinuousOn (D e (D e g)) (tsupport φ) from fun z hz ↦
      (smooth_at_D (smooth_at_D (hg z hz) e) e).continuousAt.continuousWithinAt).integrableOn_compact (μ := volume) hK)
      hφ.continuous Subset.rfl
  have e : (fun x ↦ Δ g x • φ x) = fun x ↦
      D 1 (D 1 g) x • φ x + D Complex.I (D Complex.I g) x • φ x := by
    funext x
    by_cases hx : x ∈ tsupport φ
    · rw [lap_at (hg x hx),add_smul]
    simp [image_eq_zero_of_notMem_tsupport hx]
  rw [e,integral_add (h2 _) (h2 _),← second_moving hφ hK hg,← second_moving hφ hK hg,
    ← integral_add (h1 _) (h1 _)]
  exact integral_congr_ae (Eventually.of_forall fun x ↦ by simp only [lap_at hφ.contDiffAt,smul_add])

theorem harmonic_integral (hφ : ContDiff ℝ ∞ φ) (hK : HasCompactSupport φ)
    (hg : HarmonicOnNhd g (tsupport φ)) : (∫ x,g x • Δ φ x) = 0 := by
  rw [lap_moving hφ hK (fun z hz ↦ (_root_.HarmonicAt.analyticAt (hg z hz)).contDiffAt)]
  suffices (fun x ↦ Δ g x • φ x) = 0 by rw [this];exact integral_zero _ _
  funext x
  by_cases hx : x ∈ tsupport φ
  · rw [show Δ g x = 0 from (hg x hx).2.eq_of_nhds,zero_smul];rfl
  simp [image_eq_zero_of_notMem_tsupport hx]

end Radial

end ANNS.OneVariable
