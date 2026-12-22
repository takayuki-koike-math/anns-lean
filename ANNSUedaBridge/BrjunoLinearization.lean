module

public import ANNSUedaBridge.BrjunoRadius

/-! # ANNS III.3.12. Analytic linearization from separated return scales. -/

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

namespace Brjuno
open SiegelMajorant
variable {e : ℕ → ℝ} {q r : ℝ} {k n m i j N : ℕ}


variable {Q : ℕ → ℝ}


open Schroeder
variable {R M : ℝ} {a b : ℕ → ℂ} {μ : ℂ} {f : ℂ → ℂ}

theorem Returns.nonresonant (h : Returns (gap μ) Q) (hμ : ‖μ‖ = 1) : Nonresonant μ := by
  refine ⟨norm_pos_iff.mp (by rw [hμ]; norm_num),?_⟩
  intro n hn he
  have t := h.divisor n hn
  rw [gap,he,sub_self,norm_zero] at t
  exact lt_irrefl _ t

/-- A form requiring only a sequence of separated return scales.
Applied to continued fractions below, it yields the sufficient direction of III.3.12. -/
theorem Returns.linearize (h : Returns (gap μ) Q) (hb : Condition Q) (hμ : ‖μ‖ = 1)
    (hf : AnalyticAt ℂ f 0) (h0 : f 0 = 0) (hm : deriv f 0 = μ) :
    ∃ g, Linearizing f μ g ∧ ∀ k, Linearizing f μ k → k =ᶠ[𝓝 0] g := by
  obtain ⟨p,hp⟩ := hf
  obtain ⟨R,M,hR,hM,u⟩ := majorant hp.radius_pos
  have nr := h.nonresonant hμ
  exact analytic_solution hp h0 hm nr (convergence h hb (recursion p.coeff nr)
    (fun _ hn => (gap_eq hμ hn).le) hR hM u)

end Brjuno
end
end ANNS.ChapterIII.Dynamics
