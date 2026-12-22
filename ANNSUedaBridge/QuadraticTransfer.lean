module

public import ANNSUedaBridge.TransferQuantitative

/-! # ANNS III.3.12. Equivalence with linearizability of all germs of the same multiplier. -/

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

open SmallCycles
variable {θ : ℝ} {μ : ℂ} {f g : ℂ → ℂ}

/-- III.3.13(ii). Quadratic-to-germ transfer directly, for an arbitrary
unit multiplier. No arithmetic estimate is used in this implication. -/
theorem remark_3_13_ii (hu : ‖μ‖ = 1)
    (hq : Linearizing (fun z => μ * z + z^2) μ g)
    (hf : AnalyticAt ℂ f 0) (hz : f 0 = 0) (hd : deriv f 0 = μ) :
    ∃ k, Linearizing f μ k := by
  subst μ
  obtain ⟨_,d⟩ := Transfer.exists_scale hf hz hu
  exact d.linearizes hq

namespace Quadratic

theorem Linearizable.germ (h : Linearizable θ) (G : Germ) (he : G.multiplier = rot θ) :
    G.Linearizable := by
  obtain ⟨_,hg⟩ := h
  rw [linearizable_iff,he]
  exact remark_3_13_ii (rot_norm θ) hg (G.regular _ G.zero) G.fixed he

end Quadratic

/-- The last implication of Remark III.3.12, without the finite estimate.
For the converse we simply specialize to the quadratic germ. -/
theorem remark_3_12_transfer (θ : ℝ) :
    Quadratic.Linearizable θ ↔ ∀ f : ℂ → ℂ, AnalyticAt ℂ f 0 → f 0 = 0 →
      deriv f 0 = rot θ → ∃ g, Linearizing f (rot θ) g := by
  refine ⟨?_,fun a => a _ (Quadratic.analytic θ) (Quadratic.zero θ) (Quadratic.first θ)⟩
  rintro ⟨_,hg⟩ f ha hz hd
  exact remark_3_13_ii (rot_norm θ) hg ha hz hd

end
end ANNS.ChapterIII.Dynamics
