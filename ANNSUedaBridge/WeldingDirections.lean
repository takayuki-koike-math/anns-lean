module

public import ANNSUedaBridge.WeldingCriterion

/-! # ANNS III.3.11. The half-plane test for a positive angular speed. -/

@[expose] public section
open Set Function TopologicalSpace Filter Metric
open scoped Topology Classical
open ANNS.ChapterIV.Suspension
namespace ANNS.ChapterIII.Dynamics
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1760000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false

namespace Welding
variable {f g h k u v : ℂ → ℂ} {x y z d e μ : ℂ} {r : ℝ} {U V : Set ℂ}

open ANNS.ChapterIII.SmallCycles

open scoped ContDiff
variable {l m n : ℂ → ℂ}

open scoped ComplexConjugate
variable {a b : ℂ}

theorem half_plane (p : ∀ a : ℂ, 0 < a.re → 0 ≤ (a*b).re) (t : b ≠ 0) :
    ∃ r : ℝ, 0 < r ∧ b = (r:ℂ) := by
  have h : 0 ≤ b.re := by
    simpa only [one_mul] using p 1 (by simp)
  have m : b.im = 0 := by
    by_contra e
    let a : ℂ := ⟨1,(b.re+1)/b.im⟩
    have u := p a one_pos
    rw [Complex.mul_re,show a.re = 1 from rfl,
      show a.im = _ from (rfl : a.im = (b.re+1)/b.im),div_mul_cancel₀ _ e] at u
    linarith
  have e : b = (b.re:ℂ) := Complex.ext rfl m
  exact ⟨b.re,h.lt_of_ne fun j => t (by simpa only [← j,Complex.ofReal_zero] using e),e⟩

def approach (x a : ℂ) (t : ℝ) := (1-t*a)*x

theorem approach_strict (hx : x ∈ rim) (ha : 0 < a.re) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ‖approach x a t‖ < 1 := by
  have d : a ≠ 0 := fun e => by simp [e] at ha
  have m : 0 < Complex.normSq a := by rw [Complex.normSq_eq_norm_sq]; positivity
  filter_upwards [Ioo_mem_nhdsGT (div_pos ha m)] with t ht
  have u := (lt_div_iff₀ m).mp ht.2
  have w : 0 < t := ht.1
  have q : Complex.normSq (1-(t:ℂ)*a) < 1 := by
    rw [Complex.normSq_sub,Complex.normSq_mul,Complex.normSq_ofReal,
      Complex.normSq_one,one_mul,Complex.conj_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im]
    nlinarith [mul_lt_mul_of_pos_left u w]
  rw [Complex.normSq_eq_norm_sq] at q
  have l : ‖approach x a t‖ < 1 := by
    rw [approach,norm_mul,show ‖x‖ = 1 from hx,mul_one]
    nlinarith
  exact l

theorem approach_mem (hx : x ∈ rim) (ha : 0 < a.re) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), approach x a t ∈ inside ∧ approach x a t ≠ x := by
  filter_upwards [approach_strict hx ha] with t l
  exact ⟨l.le,fun e => l.ne ((congrArg norm e).trans hx)⟩

end Welding
end
end ANNS.ChapterIII.Dynamics
