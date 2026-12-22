module

public import ANNSUedaBridge.SchroederMajorant

/-! # ANNS III.3.10. Siegel's majorant theorem applied to the actual linearizing series -/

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

namespace Schroeder
open SiegelMajorant
variable {f h : ℂ → ℂ} {a b c : ℕ → ℂ} {μ z : ℂ} {k n : ℕ}


variable {p q : Series}


variable {e : ℕ → ℝ} {α R M : ℝ}

/-- The two hypotheses of II.1.1, positivity, and comparison with the
denominators in (252). -/
structure Divisors (μ : ℂ) (e : ℕ → ℝ) (α : ℝ) : Prop where
  exponent_pos : 0 < α
  positive : ∀ n : ℕ, 0 < n → 0 < e n
  lower : ∀ n : ℕ, 0 < n → (2 * (n:ℝ)) ^ (-α) ≤ e n
  sub : ∀ p q : ℕ, q < p → 0 < q → e (p-q) ≤ e p + e q
  denominator : ∀ n : ℕ, 2 ≤ n → e (n-1) ≤ ‖μ^n - μ‖

theorem Divisors.nonresonant (h : Divisors μ e α) : Nonresonant μ := by
  have w : ∀ n : ℕ, 2 ≤ n → μ^n - μ ≠ 0 :=
    fun n hn => norm_pos_iff.mp ((h.positive (n-1) (by omega)).trans_le (h.denominator n hn))
  exact ⟨fun e => w 2 le_rfl (by simp [e]),fun n hn v =>
    w (n+1) (by omega) (by rw [pow_succ,v,one_mul,sub_self])⟩

theorem Recursion.convergence (hr : Recursion a μ b) (h : Divisors μ e α)
    (hR : 0 < R) (hM : 0 < M) (u : ∀ j : ℕ, 2 ≤ j → ‖a j‖ ≤ R * M^(j-2)) :
    Converges b :=
  general_coeff_summable e (fun j => ‖b j‖) α R M
    h.positive h.lower h.sub h.exponent_pos hR hM (by rw [hr.zero,norm_zero])
    (fun _ _ => norm_nonneg _) (by rw [hr.one,norm_one])
    (hr.magnitude u h.denominator)

theorem Divisors.linearize (h : Divisors μ e α) (hf : AnalyticAt ℂ f 0)
    (h0 : f 0 = 0) (hm : deriv f 0 = μ) :
    ∃ g, Linearizing f μ g ∧ ∀ k, Linearizing f μ k → k =ᶠ[𝓝 0] g := by
  obtain ⟨p,hp⟩ := hf
  obtain ⟨R,M,hR,hM,u⟩ := majorant hp.radius_pos
  exact analytic_solution hp h0 hm h.nonresonant
    ((recursion p.coeff h.nonresonant).convergence h hR hM u)

end Schroeder

end
end ANNS.ChapterIII.Dynamics
