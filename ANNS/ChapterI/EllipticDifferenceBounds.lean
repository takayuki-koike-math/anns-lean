module

public import ANNS.ChapterI.EllipticDifferenceL2

/-! # Extracting bounded L² subsequences of iterated differences

Rescaling by the reciprocal norm rules out escape to infinity. A different subsequence may be used for each derivative.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Topology MeasureTheory
open scoped ContDiff

namespace ANNS.EllipticLocal
open SmoothFields SmoothPartials CoordinatePDE WeakJets CompactSobolev L2Translations

variable {n : ℕ} {K L U : Set (Chart n)} {F G : ℕ → Chart n → ℂ}

def differenceWord : List (Fin n) → ℕ → L2Chart n → L2Chart n
  | [],_,u => u
  | i :: w,t,u => differenceLp i t (differenceWord w t u)

theorem differenceWord_ae (w : List (Fin n)) (t : ℕ) {u : L2Chart n}
    (hu : u =ᵐ[volume] F t) :
    differenceWord w t u =ᵐ[volume] quotients w F t := by
  induction w with
  | nil => exact hu
  | cons i w ih => exact differenceLp_ae (F := quotients w F) i t ih

def ControlledDifferences (F : ℕ → Chart n → ℂ) :=
  ∀ σ : ℕ → ℂ,Tendsto σ atTop (𝓝 0) → ∀ w,Vanishes univ (quotients w (fun t x ↦ σ t * F t x))

theorem ControlledDifferences.bounded (hc : ControlledDifferences F)
    {u : ℕ → L2Chart n} (hu : ∀ t,u t =ᵐ[volume] F t) (w : List (Fin n)) :
    ∃ C : ℝ,∃ᶠ t in atTop, ‖differenceWord w t (u t)‖ ≤ C := by
  let v := fun t ↦ differenceWord w t (u t)
  by_contra! h
  have ht : Tendsto (fun t ↦ ‖v t‖) atTop atTop :=
    tendsto_atTop.2 fun C ↦ (h C).mono fun _ ht ↦ ht.le
  let σ := fun t ↦ Complex.ofReal ((‖v t‖)⁻¹)
  have hs : Tendsto σ atTop (𝓝 0) := by
    simpa only [σ,comp_apply,Complex.ofReal_zero] using (tendsto_inv_atTop_zero.comp ht).ofReal
  have hv := hc σ hs w
  rw [quotients_scale] at hv
  have hzero := hv.norm_zero (u := fun t ↦ σ t • v t) (by
    intro t
    filter_upwards [Lp.coeFn_smul (σ t) (v t),differenceWord_ae w t (hu t)] with x hx he
    rw [hx,Pi.smul_apply,he,smul_eq_mul])
  obtain ⟨t,ht₁,ht₂⟩ := ((ht.eventually (eventually_gt_atTop 0)).and
    (hzero.eventually (gt_mem_nhds zero_lt_one))).exists
  change ‖σ t • v t‖ < 1 at ht₂
  rw [norm_smul,Complex.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),inv_mul_cancel₀ ht₁.ne'] at ht₂
  exact lt_irrefl _ ht₂

end ANNS.EllipticLocal
