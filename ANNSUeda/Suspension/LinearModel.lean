module

public import ANNSUeda.Suspension.Proposition71
public import ANNSUeda.Suspension.PeriodicGerm

/-! # ANNS IV.7. The marked suspension of the derivative and normalized equivalence. -/

@[expose] public section
open Set Filter Function
open scoped Topology Manifold ContDiff Classical
namespace ANNS.ChapterIV.Suspension
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1750000
set_option synthInstance.maxHeartbeats 220000
set_option maxRecDepth 4200

open ANNS ANNS.ChapterIII.EllipticVariation
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
namespace Data
variable (S : Data) {z u w : ℂ} {p q r : ℂ × ℂ}

theorem derivative_model : ∃ h : Germ, (h.e : ℂ → ℂ) = (fun w => S.μ * w) :=
  Germ.represents (analyticAt_const.mul analyticAt_id) (mul_zero _) (by
    rw [((hasDerivAt_id' (0:ℂ)).const_mul S.μ).deriv,mul_one]
    exact S.germ.nonzero)

def model : Data := ⟨S.τ,S.upper,S.derivative_model.choose⟩

theorem model_value (w : ℂ) : S.model.f w = S.μ * w :=
  congrFun S.derivative_model.choose_spec w

theorem model_multiplier : S.model.μ = S.μ := by
  change deriv S.derivative_model.choose.e 0 = _
  rw [S.derivative_model.choose_spec,((hasDerivAt_id' (0:ℂ)).const_mul S.μ).deriv,mul_one]

theorem model_relation (h : S.model.Related p q) : p.2 = S.factor p q * q.2 := by
  rcases h.2 with ⟨a,b⟩|⟨a,b⟩|⟨a,b⟩
  · rw [S.factor_level a,one_mul,b]
  · rw [S.factor_up a,b,S.model_value]
  · rw [S.factor_down a,b,S.model_value,inv_mul_cancel_left₀ S.germ.nonzero]

theorem conjugate_model : S.Conjugate S.model ↔ S.germ.Linearizable := by
  constructor
  · rintro ⟨h,ha,h0,hd,he⟩
    let g := fun w => (deriv h 0)⁻¹ * h w
    have ha' : AnalyticAt ℂ g 0 := analyticAt_const.mul ha
    have hg : deriv g 0 = 1 := by
      rw [show deriv g 0 = _ from (ha.differentiableAt.hasDerivAt.const_mul (deriv h 0)⁻¹).deriv,
        inv_mul_cancel₀ hd]
    obtain ⟨k,hk⟩ := Germ.represents ha' (by simp [g,h0]) (hg.trans_ne one_ne_zero)
    refine ⟨k,by unfold Germ.multiplier; rw [hk,hg],?_⟩
    filter_upwards [he] with w hw
    simp only [comp_apply,S.model_value] at hw
    rw [hk]
    change (deriv h 0)⁻¹ * h (S.f w) = S.μ * ((deriv h 0)⁻¹ * h w)
    rw [← hw,mul_left_comm]
  · rintro ⟨k,_,he⟩
    refine ⟨k.e,k.regular _ k.zero,k.fixed,k.nonzero,?_⟩
    filter_upwards [he] with w hw
    exact (S.model_value _).trans hw.symm

/-- A tubular comparison which preserves both auxiliary structures. -/
theorem model_iff :
    S.Isomorphic S.model ↔ S.germ.Linearizable :=
  (S.proposition_4_7_1 (T := S.model) rfl).trans S.conjugate_model

end Data

end
end ANNS.ChapterIV.Suspension
