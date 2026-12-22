import ANNSUedaBridge.CremerFormalConclusion
open ANNS.ChapterIII.Dynamics ANNS.ChapterIII.Dynamics.Schroeder
open ANNS.ChapterIII.SmallCycles Metric Filter
open scoped Topology
noncomputable section
variable {A r : ℝ} {d : ℕ} {μ : ℂ} {P : Polynomial ℂ} {p q : Series} {h : ℂ → ℂ}

example (a : Normalized P d μ) (u : ‖μ‖ = 1) (b : Aperiodic μ)
    (l : 1 < A) (c : Cremer d A μ) :
    ¬ ∃ H r, RotationModel (value P) μ H r :=
  (proposition_3_14_formal a u b l c).2.2

example (a : Normalized P d μ) (u : ‖μ‖ = 1) (b : Aperiodic μ)
    (l : 1 < A) (c : Cremer d A μ) (v : HasFPowerSeriesAt (value P) p 0)
    (t : FormalCoordinate p μ q) {w : ℂ} (s : w ≠ 0) :
    ¬ Tendsto (fun n : ℕ => q.coeff n * w^n) atTop (𝓝 0) :=
  radius_zero_terms (t.cremer_zero a u b l c v) s

example (a : Normalized P d μ) (u : ‖μ‖ = 1) (b : Aperiodic μ)
    (l : 1 < A) (c : Cremer d A μ)
    (v : AnalyticAt ℂ h 0) (z : h 0 = 0) (s : deriv h 0 ≠ 0) (x : 0 < r) :
    ¬ ∀ w ∈ ball (0:ℂ) r, value P (h w) = h (μ*w) :=
  no_open_rotation a u b l c v z s x
end
#print axioms ANNS.ChapterIII.Dynamics.Schroeder.FormalCoordinate
#print axioms ANNS.ChapterIII.Dynamics.Schroeder.formal_coordinate_unique
#print axioms ANNS.ChapterIII.Dynamics.Schroeder.FormalCoordinate.recurrence
#print axioms ANNS.ChapterIII.Dynamics.Schroeder.FormalCoordinate.coefficients_eq
#print axioms ANNS.ChapterIII.Dynamics.Schroeder.FormalCoordinate.of_radius
#print axioms ANNS.ChapterIII.Dynamics.Schroeder.FormalCoordinate.radius_iff
#print axioms ANNS.ChapterIII.Dynamics.Schroeder.FormalCoordinate.inverse
#print axioms ANNS.ChapterIII.Dynamics.Schroeder.FormalCoordinate.not_summable
#print axioms ANNS.ChapterIII.Dynamics.Schroeder.model_germ
#print axioms ANNS.ChapterIII.Dynamics.Schroeder.model_iff
#print axioms ANNS.ChapterIII.Dynamics.Schroeder.no_analytic_coordinate
#print axioms ANNS.ChapterIII.Dynamics.Schroeder.cremer_no_model
#print axioms ANNS.ChapterIII.Dynamics.Schroeder.nonresonant_of_unit
#print axioms ANNS.ChapterIII.Dynamics.Schroeder.FormalCoordinate.cremer_zero
#print axioms ANNS.ChapterIII.Dynamics.Schroeder.cremer_formal
#print axioms ANNS.ChapterIII.Dynamics.Schroeder.radius_zero_terms
#print axioms ANNS.ChapterIII.Dynamics.Schroeder.radius_zero_point
#print axioms ANNS.ChapterIII.Dynamics.Schroeder.inverse_of_positive
#print axioms ANNS.ChapterIII.Dynamics.Schroeder.FormalCoordinate.inverse_diverges
#print axioms ANNS.ChapterIII.Dynamics.Schroeder.scale_coordinate
#print axioms ANNS.ChapterIII.Dynamics.Schroeder.no_open_rotation
#print axioms ANNS.ChapterIII.Dynamics.proposition_3_14_formal
