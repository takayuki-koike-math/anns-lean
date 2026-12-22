module

public import ANNSUedaBridge.CremerFormalDisc

/-! # ANNS III.3.14. The formal and analytic conclusions for the same polynomial. -/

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
open ANNS.ChapterIII.SmallCycles ANNS.ChapterIV.Suspension Schroeder
open scoped ENNReal
variable {A r : ℝ} {d : ℕ} {μ : ℂ} {P : Polynomial ℂ}
/-- III.3.14, including the paragraph after the proof on p. 568.
The formal and analytic alternatives concern this fixed point only. -/
theorem proposition_3_14_formal (a : Normalized P d μ) (u : ‖μ‖ = 1) (b : Aperiodic μ)
    (l : 1 < A) (c : Cremer d A μ) :
    (∃ p q : Series, HasFPowerSeriesAt (value P) p 0 ∧ FormalCoordinate p μ q ∧
      (∀ t, FormalCoordinate p μ t → t = q) ∧ q.radius = 0 ∧
      (∀ z : ℂ, z ≠ 0 → ¬ Summable (fun n : ℕ => q.coeff n * z^n)) ∧
      ∃ t : Series, t.coeff 0 = 0 ∧ t.coeff 1 = 1 ∧
        t.comp q = FormalMultilinearSeries.id ℂ ℂ 0 ∧
        q.comp t = FormalMultilinearSeries.id ℂ ℂ 0 ∧ t.radius = 0) ∧
    (¬ ∃ h, Linearizing (value P) μ h) ∧ (¬ ∃ H r, RotationModel (value P) μ H r) := by
  have ha : AnalyticAt ℂ (value P) 0 := DifferentiableOn.analyticAt (s := univ)
    (fun x _ => (P.hasDerivAt x).differentiableAt.differentiableWithinAt) univ_mem
  obtain ⟨p,v⟩ := ha
  obtain ⟨q,w,g,h,_⟩ := cremer_formal a u b l c v
  obtain ⟨t,y,e,j,k,r,_⟩ := w.inverse_diverges h
  exact ⟨⟨p,q,v,w,g,h,fun _ s => radius_zero_point h s,t,y,e,j,k,r⟩,
    no_analytic_coordinate a u b l c,cremer_no_model a u b l c⟩

end
end ANNS.ChapterIII.Dynamics
