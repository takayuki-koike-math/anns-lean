module

public import ANNSUedaBridge.SmallCyclesEquation

/-! # ANNS III.3.14–15, IV.7.4. The root estimate (257), counted with multiplicity. -/

@[expose] public section
open Set Filter Function
open scoped Topology Manifold ContDiff Classical
namespace ANNS.ChapterIII.SmallCycles
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1750000
set_option synthInstance.maxHeartbeats 220000
set_option maxRecDepth 4200


open ANNS.ChapterIV.Suspension Polynomial
open Metric
variable {P Q : ℂ[X]} {n m d : ℕ} {μ w : ℂ} {A : ℝ}


def bound (d : ℕ) (μ : ℂ) (n : ℕ) : ℝ := ‖1 - μ^n‖ ^ (((d^n-1 : ℕ) : ℝ)⁻¹)

def Aperiodic (μ : ℂ) := ∀ n : ℕ, 0 < n → μ^n ≠ 1

/-- Use the extended nonnegative reals so that a divergent sequence
can never acquire a zero lower limit by default. -/
def Cremer (d : ℕ) (A : ℝ) (μ : ℂ) : Prop :=
  liminf (fun n : ℕ => ENNReal.ofReal (A^n * bound d μ n)) atTop = 0

namespace Normalized
variable (h : Normalized P d μ)
include h

theorem formula_257 (hm : Aperiodic μ) (hn : 0 < n) :
    ∃ w : ℂ, w ≠ 0 ∧ ‖w‖ ≤ bound d μ n ∧ IsPeriodicPt (value P) n w := by
  obtain ⟨ha,hb,hc⟩ := h.reduced_data hn
  obtain ⟨w,he,hw,ht⟩ := small_root ha (by rwa [hb])
    (by rw [h.reduced_zero]; exact sub_ne_zero.mpr (hm n hn))
  rw [radius,h.reduced_zero,hb,norm_sub_rev] at ht
  exact ⟨w,hw,ht,h.reduced_root n he⟩

end Normalized

end
end ANNS.ChapterIII.SmallCycles
