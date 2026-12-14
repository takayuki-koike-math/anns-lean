module

public import ANNS.ChapterI.GreenePoissonWeak

/-! # Solving the local regularity and representation problem using I.8.40
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Topology Bundle TopologicalSpace MeasureTheory
open scoped ContDiff Manifold

namespace ANNS.GreeneWu
open EllipticLocal CoordinatePDE

variable {n : ℕ} {U K : Set (Chart n)} {x : Chart n}
    {f g : Chart n → ℝ} {F G : Chart n → ℂ}

namespace Divergence
variable {P : Divergence n}

variable {L : Functional (Chart n)}

theorem real_rep (ho : IsOpen U) (hL : OrderZero U L)
    (hF : ContDiffOn ℝ ∞ F U)
    (he : IsRepresentative (fun _ : Fin 1 ↦ realDistribution L ⟨U,ho⟩ hL) (fun _ ↦ F) U)
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (hs : tsupport f ⊆ U) :
    L f = ∫ y,(F y).re * f y := by
  let φ := fun y ↦ (f y : ℂ)
  have hφ : ContDiff ℝ ∞ φ := Complex.ofRealCLM.contDiff.comp hf
  have ht := comp_support Complex.ofRealCLM (map_zero _) f
  have hd : HasCompactSupport φ := hc.of_isClosed_subset (isClosed_tsupport _) ht
  have hu : tsupport φ ⊆ U := ht.trans hs
  have ha := (realDistribution_value L ⟨U,ho⟩ hL hφ hd hu).symm.trans (he 0 φ hφ hd hu)
  have hi := density_integrable ho hF hφ hd hu
  change (complexify L φ).re = _
  rw [ha,densityPair]
  change Complex.reCLM (∫ y,F y * φ y) = _
  rw [← Complex.reCLM.integral_comp_comm hi]
  apply integral_congr_ae
  filter_upwards with y
  simp [φ]

/-- The data and test functions in the conclusion are real. Values outside U
are immaterial. Neither boundary conditions nor completeness are needed. -/
theorem WeakPoisson.regularity (hw : P.WeakPoisson U L g) (h : P.Good U)
    (ho : IsOpen U) (hg : ContDiffOn ℝ ∞ g U) (hL : OrderZero U L) :
    ∃ u : Chart n → ℝ,ContDiffOn ℝ ∞ u U ∧ EqOn (P.delta u) g U ∧
      ∀ f : Chart n → ℝ,ContDiff ℝ ∞ f → HasCompactSupport f → tsupport f ⊆ U →
        L f = ∫ y,u y * f y := by
  obtain ⟨B⟩ := h.model_exists ho
  let t := fun _ : Fin 1 ↦ realDistribution L ⟨U,ho⟩ hL
  let w := fun _ : Fin 1 ↦ fun y ↦ ((P.ρ y * g y : ℝ) : ℂ)
  have hs : ∀ a,ContDiffOn ℝ ∞ (w a) U := fun _ ↦
    Complex.ofRealCLM.contDiff.comp_contDiffOn (h.density.mul hg)
  have he : DistributionEquation U B.A t w := hw.equation B h ho hg hL
  obtain ⟨v,hv,hr⟩ := distribution_chart ho (Ω := ⟨U,ho⟩) Subset.rfl
    (fun _ ↦ B.elliptic h) B.smooth hs he
  have hv' : v = fun _ ↦ v 0 := by funext i; rw [Subsingleton.elim i 0]
  refine ⟨fun y ↦ (v 0 y).re,Complex.reCLM.contDiff.comp_contDiffOn (hv 0),?_,
    fun _ ↦ real_rep ho hL (hv 0) (by rwa [← hv'])⟩
  intro y hy
  have ha := (classical_distribution_iff ho B.smooth hv hr hs).mp he 0 hy
  rw [hv',B.run ho Subset.rfl (hv 0) 0 hy] at ha
  have hi := h.project Complex.reCLM ho (hv 0) hy
  rw [ha] at hi
  exact mul_left_cancel₀ (h.positive y hy).ne' hi.symm

end Divergence

end ANNS.GreeneWu
