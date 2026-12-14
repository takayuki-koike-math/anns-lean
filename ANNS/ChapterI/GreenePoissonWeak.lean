module

public import ANNS.ChapterI.GreeneRealCharge

/-! # Local Poisson equations on order-zero distributions in real coordinates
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

theorem delta_const (P : Divergence n) (b : ℝ) : P.delta (fun _ ↦ b) = 0 := by
  funext y
  have he (i j : Fin n) : P.flux (fun _ ↦ b) i j = fun _ ↦ 0 := by funext; simp [flux,rd]
  simp [delta,rd,he]

theorem delta_off (P : Divergence n) (hx : x ∉ tsupport f) : P.delta f x = 0 := by
  rw [P.delta_congr (notMem_tsupport_iff_eventuallyEq.mp hx)]
  exact congrFun (P.delta_const 0) x

theorem delta_support (P : Divergence n) (f : Chart n → ℝ) : tsupport (P.delta f) ⊆ tsupport f :=
  closure_minimal (fun _ h ↦ by_contra (fun hx ↦ h (P.delta_off hx))) (isClosed_tsupport _)

def WeakPoisson (P : Divergence n) (U : Set (Chart n)) (L : Functional (Chart n))
    (g : Chart n → ℝ) : Prop :=
  ∀ f : Chart n → ℝ,ContDiff ℝ ∞ f → HasCompactSupport f → tsupport f ⊆ U →
    L (fun y ↦ P.ρ y * P.delta f y) = ∫ y,(P.ρ y * g y) * f y

variable {L : Functional (Chart n)}

theorem Model.project_transpose (B : Model P U) (h : P.Good U) (ho : IsOpen U)
    (hf : ContDiff ℝ ∞ F) (hc : HasCompactSupport F) (hs : tsupport F ⊆ U)
    (p : ℂ →L[ℝ] ℝ) :
    (fun y ↦ p (transposeSystem B.A (fun _ ↦ F) 0 y)) =
      fun y ↦ P.ρ y * P.delta (fun z ↦ p (F z)) y := by
  funext y
  by_cases hy : y ∈ U
  · rw [B.transpose h ho hf hc hs hy,h.project p ho hf.contDiffOn hy]
  · have hy' : y ∉ tsupport F := fun he ↦ hy (hs he)
    rw [image_eq_zero_of_notMem_tsupport (fun ht ↦ hy' (transpose_support B.A
        (isClosed_tsupport F) (fun _ ↦ Subset.rfl) 0 ht)),map_zero,
      P.delta_off (fun ht ↦ hy' (comp_support p (map_zero p) _ ht)),mul_zero]

theorem WeakPoisson.project (hw : P.WeakPoisson U L g) (B : Model P U)
    (h : P.Good U) (ho : IsOpen U) (hg : ContDiffOn ℝ ∞ g U)
    (hf : ContDiff ℝ ∞ F) (hc : HasCompactSupport F) (hs : tsupport F ⊆ U)
    (p : ℂ →L[ℝ] ℝ) :
    L (fun y ↦ p (transposeSystem B.A (fun _ ↦ F) 0 y)) =
      p (densityPair (fun y ↦ ((P.ρ y * g y : ℝ) : ℂ)) F) := by
  have hi := density_integrable ho
    (Complex.ofRealCLM.contDiff.comp_contDiffOn (h.density.mul hg)) hf hc hs
  have ht := comp_support p (map_zero p) F
  rw [B.project_transpose h ho hf hc hs p,hw (fun z ↦ p (F z)) (p.contDiff.comp hf)
    (hc.of_isClosed_subset (isClosed_tsupport _) ht) (ht.trans hs)]
  unfold densityPair
  change _ = p (∫ y,Complex.ofRealCLM (P.ρ y * g y) * F y)
  change Integrable (fun y ↦ Complex.ofRealCLM (P.ρ y * g y) * F y) volume at hi
  rw [← p.integral_comp_comm hi]
  apply integral_congr_ae
  filter_upwards with y
  exact (p.map_smul (P.ρ y * g y) (F y)).symm

theorem WeakPoisson.equation (hw : P.WeakPoisson U L g) (B : Model P U)
    (h : P.Good U) (ho : IsOpen U) (hg : ContDiffOn ℝ ∞ g U) (hL : OrderZero U L) :
    DistributionEquation U B.A (fun _ ↦ realDistribution L ⟨U,ho⟩ hL)
      (fun _ y ↦ ((P.ρ y * g y : ℝ) : ℂ)) := by
  intro K hs hc ψ hf ht
  have h₁ := smooth_transpose_test ho B.smooth hs hc hf ht 0
  have h₂ := transpose_support B.A hc.isClosed ht 0
  have h₃ := hc.of_isClosed_subset (isClosed_tsupport _) h₂
  rw [Fin.sum_univ_one,Fin.sum_univ_one,realDistribution_value L ⟨U,ho⟩ hL h₁ h₃ (h₂.trans hs)]
  have he : ψ = fun _ ↦ ψ 0 := by funext i; rw [Subsingleton.elim i 0]
  have hi := hw.project B h ho hg (hf 0)
    (hc.of_isClosed_subset (isClosed_tsupport _) (ht 0)) ((ht 0).trans hs)
  rw [he]
  exact Complex.ext (hi Complex.reCLM) (hi Complex.imCLM)

end Divergence

end ANNS.GreeneWu
