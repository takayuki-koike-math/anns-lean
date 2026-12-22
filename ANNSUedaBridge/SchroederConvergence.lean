module

public import ANNSUedaBridge.SchroederFormalSeries

/-! # ANNS III.3.10. From absolute convergence to a unique normalized linearizing germ -/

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


theorem formal_unique (hμ : Nonresonant μ) (hp : p.coeff 0 = 0) (ht : p.coeff 1 = μ) :
    ∃! q : Series, q.coeff 0 = 0 ∧ q.coeff 1 = 1 ∧
      p.comp q = q.compContinuousLinearMap (dilation μ) := by
  let b := coefficients p.coeff μ
  have hr := recursion p.coeff hμ
  refine ⟨expansion b,?_,?_⟩
  · have e : Recursion p.coeff μ (expansion b).coeff := (expansion_coeff b).symm ▸
      (show Recursion p.coeff μ b from hr)
    exact ⟨e.zero,e.one,(equation_iff hp ht e.zero e.one).mpr e⟩
  rintro q ⟨u,v,w⟩
  have t := Recursion.unique hμ ((equation_iff hp ht u v).mp w) hr
  exact coefficient_ext fun n => congrFun (t.trans (expansion_coeff b).symm) n

theorem unique (hf : HasFPowerSeriesAt f p 0) (hz : f 0 = 0) (hm : deriv f 0 = μ)
    (hμ : Nonresonant μ) {g : ℂ → ℂ} (u : Linearizing f μ h) (v : Linearizing f μ g) :
    h =ᶠ[𝓝 0] g := by
  obtain ⟨q,hq⟩ := u.analytic
  obtain ⟨r,hr⟩ := v.analytic
  have t := Recursion.unique hμ ((analytic_iff hf hz hm hq).mp u) ((analytic_iff hf hz hm hr).mp v)
  exact (same_germ hq hr).mpr (coefficient_ext fun n => congrFun t n)

def Converges (b : ℕ → ℂ) : Prop :=
  ∃ ρ : ℝ, 0 < ρ ∧ Summable (fun n : ℕ => ‖b n‖ * ρ ^ n)

theorem Converges.radius (t : Converges b) : 0 < (expansion b).radius := by
  obtain ⟨ρ,v,u⟩ := t
  let r : NNReal := ⟨ρ,v.le⟩
  refine lt_of_lt_of_le (ENNReal.coe_pos.mpr (show 0 < r from v))
    ((expansion b).le_radius_of_summable ?_)
  simp only [expansion,FormalMultilinearSeries.ofScalars_norm]
  exact u

theorem analytic_solution (hf : HasFPowerSeriesAt f p 0) (hz : f 0 = 0)
    (hm : deriv f 0 = μ) (hμ : Nonresonant μ)
    (u : Converges (coefficients p.coeff μ)) :
    ∃ h, Linearizing f μ h ∧ ∀ k, Linearizing f μ k → k =ᶠ[𝓝 0] h := by
  have hv := ((expansion _).hasFPowerSeriesOnBall u.radius).hasFPowerSeriesAt
  have w := (analytic_iff hf hz hm hv).mpr (by rw [expansion_coeff]; exact recursion _ hμ)
  exact ⟨_,w,fun _ v => unique hf hz hm hμ v w⟩

end Schroeder

end
end ANNS.ChapterIII.Dynamics
