module

public import ANNSUedaBridge.SchwarzianInverseD

/-! # ANNS III.3.13. Existence and uniqueness via the established majorant theorem. -/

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

namespace Schwarzian
variable {f g h u v : ℂ → ℂ} {x z μ : ℂ} {n : ℕ}

open Schroeder
variable {p q : Schroeder.Series} {a b : ℕ → ℂ} {c : ℝ}

theorem Gap.divisors (w : Gap μ c) (hμ : ‖μ‖ = 1) :
    ∃ α : ℝ, Divisors μ (gap μ) α := by
  obtain ⟨α,h,v⟩ := absorb (τ:=2) w.pos (by norm_num)
  have t : ∀ n : ℕ, 0 < n → c / (n:ℝ)^(2:ℝ) ≤ gap μ n := by
    intro n hn
    rw [Real.rpow_two,gap,norm_sub_rev]
    exact w.lower n hn
  refine ⟨α,h,fun n hn => lt_of_lt_of_le ?_ (t n hn),
    fun n hn => (v n hn).trans (t n hn),fun _ _ ht _ => gap_sub hμ ht.le,
    fun _ hu => (gap_eq hμ hu).le⟩
  have := w.pos
  positivity

theorem linear_jet (p : Jet f μ) (l : Linearizing f μ h)
    (w : μ^2 - μ ≠ 0) : Jet h 1 := by
  refine ⟨l.analytic,l.zero,l.first,?_⟩
  have e : f ∘ h =ᶠ[𝓝 0] h ∘ R μ := l.equation
  have a : AnalyticAt ℂ f (h 0) := by rw [l.zero]; exact p.analytic
  have d : AnalyticAt ℂ h (R μ 0) := by rw [rot_zero]; exact l.analytic
  have r := e.deriv.deriv_eq
  rw [second_comp a l.analytic,second_comp d (rot_jet μ).analytic,l.zero,
    p.second,p.first,rot_zero,rot_second,rot_first] at r
  apply mul_left_cancel₀ w
  linear_combination -r

/-- For the arithmetic example in III.3.13, the fixed-point equation
has a unique normalized solution as a germ. This proof uses III.3.10's
majorants, independently of the Banach-space estimates. -/
theorem Gap.fixed (w : Gap μ c) (hμ : ‖μ‖ = 1) (p : Jet f μ) :
    ∃ h, Jet h 1 ∧ D μ (S h) =ᶠ[𝓝 0] pull f h ∧
      ∀ g, Jet g 1 → D μ (S g) =ᶠ[𝓝 0] pull f g → g =ᶠ[𝓝 0] h := by
  obtain ⟨α,t⟩ := w.divisors hμ
  obtain ⟨h,e,u⟩ := t.linearize p.analytic p.zero p.first
  have b := t.nonresonant
  have q := linear_jet p e (b.sub_ne le_rfl)
  exact ⟨h,q,(fixed_iff p q b.1).mp e,fun _ v s => u _ ((fixed_iff p v b.1).mpr s)⟩

end Schwarzian
end
end ANNS.ChapterIII.Dynamics
