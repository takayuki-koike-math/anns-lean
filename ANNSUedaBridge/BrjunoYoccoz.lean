module

public import ANNSUedaBridge.GaussBrjuno
public import ANNSUedaBridge.QuadraticTransfer
public import ANNSUedaBridge.QuadraticMarmi
public import ANNSUedaBridge.StabilityIrrational

/-! # ANNS III.3.12. The Brjuno–Yoccoz criterion, without a finite-estimate hypothesis. -/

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

open ANNS.ChapterIII.SmallCycles
namespace Quadratic
variable {θ : ℝ}

theorem Linearizable.irrational (d : Linearizable θ) : Irrational θ := by
  obtain ⟨H,e⟩ := d
  obtain ⟨r,p,b⟩ := Metric.mem_nhds_iff.mp e.analytic.eventually_analyticAt
  have h : Stability.Disc θ r H := ⟨p,e,fun _ hw => b hw⟩
  exact h.irrational

/-- The converse for the quadratic family. The estimate used here is the
one-step change of the radius of a whole class of normalized maps. -/
theorem Linearizable.brjuno (d : Linearizable θ) : IsBrjuno θ := by
  obtain ⟨r,h⟩ := Renormalization.quadratic_initial d
  exact h.brjuno d.irrational

theorem brjuno_yoccoz (h : Irrational θ) : Linearizable θ ↔ IsBrjuno θ :=
  ⟨Linearizable.brjuno,of_brjuno h⟩

theorem criterion (θ : ℝ) : Linearizable θ ↔ Irrational θ ∧ IsBrjuno θ :=
  ⟨fun d => ⟨d.irrational,d.brjuno⟩,fun d => of_brjuno d.1 d.2⟩

theorem marmi_criterion (h : Irrational θ) :
    (∃ k, Linearizing (marmi θ) (rot θ) k) ↔ IsBrjuno θ :=
  (marmi_iff θ).symm.trans (brjuno_yoccoz h)

end Quadratic

/-- ANNS v1.2, pp. 566–567. The only hypothesis is irrationality.
The forward series argument is also available as remark_3_12_sufficient. -/
theorem remark_3_12_unconditional {θ : ℝ} (h : Irrational θ) :
    (Quadratic.Linearizable θ ↔ IsBrjuno θ) ∧
    (Quadratic.Linearizable θ ↔ ∀ f : ℂ → ℂ, AnalyticAt ℂ f 0 → f 0 = 0 →
      deriv f 0 = rot θ → ∃ g, Linearizing f (rot θ) g) :=
  ⟨Quadratic.brjuno_yoccoz h,remark_3_12_transfer θ⟩

theorem brjuno_iff_all {θ : ℝ} (h : Irrational θ) :
    IsBrjuno θ ↔ ∀ f : ℂ → ℂ, AnalyticAt ℂ f 0 → f 0 = 0 →
      deriv f 0 = rot θ → ∃ g, Linearizing f (rot θ) g :=
  (Quadratic.brjuno_yoccoz h).symm.trans (remark_3_12_transfer θ)

end
end ANNS.ChapterIII.Dynamics
