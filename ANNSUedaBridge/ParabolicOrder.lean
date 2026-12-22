module

public import ANNSUedaBridge.DynamicsInverseCoordinate
public import ANNSUedaBridge.DynamicsLeadingTerm
public import ANNSUeda.Suspension.InputJet

/-! # ANNS III.3.16. Equation (259) for a nontrivial return with root of unity multiplier. -/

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

variable {F G f g u v b : ℂ → ℂ} {a c z w : ℂ} {k q n m : ℕ}

/-- Equation (259), with an analytic multiple of w^(k+2) as remainder. -/
structure Parabolic (F : ℂ → ℂ) (k : ℕ) (a : ℂ) : Prop where
  positive : 0 < k
  term : Leading (fun w => F w - w) (k+1) a

theorem equation_259 (H : Germ) (hr : H.multiplier^q = 1)
    (hu : ¬ (H.e : ℂ → ℂ)^[q] =ᶠ[𝓝 0] id) :
    ∃ k : ℕ, ∃ a : ℂ, Parabolic ((H.e : ℂ → ℂ)^[q]) k a := by
  let e := fun w => (H.e : ℂ → ℂ)^[q] w - w
  have h : Fixed e := by
    refine ⟨(H.iterate_analytic q).sub analyticAt_id,?_,?_⟩
    · exact sub_eq_zero.mpr (H.iterate_fixed_zero q)
    intro t
    exact hu (t.mono fun _ hz => sub_eq_zero.mp hz)
  have p : Superattracting e := by
    have d := (H.iterate_deriv q).sub (hasDerivAt_id' (0:ℂ))
    rw [hr,sub_self] at d
    exact d.deriv
  obtain ⟨d,hd,a,he⟩ := h.leading p
  cases d with
  | zero => omega
  | succ k => exact ⟨k,a,⟨by omega,he⟩⟩

namespace Parabolic
variable (p : Parabolic F k a)
include p

theorem ne : a ≠ 0 := p.term.1

theorem contact : ∃ b : ℂ → ℂ, Jet.Contact F id (k+1) b ∧ b 0 = a := by
  obtain ⟨b,hb,v,t⟩ := (leading_iff p.ne).mp p.term
  exact ⟨b,⟨hb,t⟩,v⟩

theorem expansion : ∃ b, AnalyticAt ℂ b 0 ∧ ∀ᶠ w in 𝓝 (0:ℂ),
    F w = w + a*w^(k+1) + w^(k+2)*b w := by
  obtain ⟨b,hb,t⟩ := p.term.2
  refine ⟨b,hb,?_⟩
  filter_upwards [t] with w hw
  linear_combination hw

end Parabolic
end
end ANNS.ChapterIII.Dynamics
