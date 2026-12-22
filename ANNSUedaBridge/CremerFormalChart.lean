module

public import ANNSUedaBridge.CremerFormalInverse

/-! # ANNS III.3.14. A Siegel subdisk provides a convergent coordinate germ at its center. -/

@[expose] public section
open Set Function TopologicalSpace Filter Metric
open scoped Topology Classical
namespace ANNS.ChapterIII.Dynamics
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1760000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false
namespace Schroeder
open ANNS.ChapterIII.SmallCycles ANNS.ChapterIV.Suspension
open scoped ENNReal
variable {θ A r : ℝ} {d j n : ℕ} {μ : ℂ} {p q t : Series} {b : ℕ → ℂ}
  {f g h : ℂ → ℂ} {P : Polynomial ℂ} {H : Germ}
theorem model_germ (l : RotationModel f μ H r) : Linearizing f μ H.e := by
  refine ⟨H.regular _ H.zero,H.fixed,l.first,?_⟩
  filter_upwards [closedBall_mem_nhds (0:ℂ) l.radius] with z hz
  exact l.equation _ hz

theorem model_iff (ha : AnalyticAt ℂ f 0) (hu : ‖μ‖ = 1) :
    (∃ H r, RotationModel f μ H r) ↔ ∃ h, Linearizing f μ h := by
  constructor
  · rintro ⟨_,_,l⟩
    exact ⟨_,model_germ l⟩
  rintro ⟨_,l⟩
  obtain ⟨H,r,_,t,_⟩ := rotation_model ha hu l (S:=univ) univ_mem
  exact ⟨H,r,t⟩

theorem no_analytic_coordinate (a : Normalized P d μ) (u : ‖μ‖ = 1) (b : Aperiodic μ)
    (l : 1 < A) (c : Cremer d A μ) : ¬ ∃ h, Linearizing (value P) μ h := by
  obtain ⟨_,G,e,t,w⟩ := proposition_3_14 a u b l c
  rw [linearizable_iff,e,t] at w
  exact w
end Schroeder
end
end ANNS.ChapterIII.Dynamics
