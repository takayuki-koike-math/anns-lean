import ANNSUedaBridge.CremerGrowth
open Set MeasureTheory Filter
open scoped Topology
open ANNS.ChapterIII.Dynamics ANNS.ChapterIII.Dynamics.CremerMeasure
open ANNS.ChapterIII.SmallCycles
noncomputable section
section
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
variable {d : ℕ} {A θ : ℝ}

example (p : 2 ≤ d) (u : 1 < A) :
    parameters d A ∈ residual Angles ∧ IsGδ (parameters d A) ∧
      Dense (parameters d A) ∧ ¬ (parameters d A).Countable ∧ volume (parameters d A) = 0 :=
  proposition_3_15_measure p u

example (p : 2 ≤ d) (u : 1 < A) (w : (θ:Angles) ∈ parameters d A) :
    Irrational θ ∧ ¬ IsBrjuno θ := excludes_brjuno p u w

example (p : 2 ≤ d) (u : 1 < A) (w : (θ:Angles) ∈ parameters d A) :
    ∀ r > 0, ¬ CircleKAM.LocalOnStrip θ r := (excludes_linearization p u w).2.2

example (j : ANNS.ChapterI.Diophantine θ) (p : 2 ≤ d) :
    Tendsto (bound d (rot θ)) atTop (𝓝 1) := root_limit j p

example (j : ANNS.ChapterI.Diophantine θ) (p : 2 ≤ d) (u : 1 < A) :
    Tendsto (fun n : ℕ => A^n * bound d (rot θ) n) atTop atTop :=
  diophantine_growth j p u
end
end
#print axioms ANNS.ChapterIII.Dynamics.CremerMeasure.level
#print axioms ANNS.ChapterIII.Dynamics.CremerMeasure.level_open
#print axioms ANNS.ChapterIII.Dynamics.CremerMeasure.level_dense
#print axioms ANNS.ChapterIII.Dynamics.CremerMeasure.cremer_levels
#print axioms ANNS.ChapterIII.Dynamics.CremerMeasure.irrational_gdelta
#print axioms ANNS.ChapterIII.Dynamics.CremerMeasure.cremer_gdelta
#print axioms ANNS.ChapterIII.Dynamics.CremerMeasure.parameters_gdelta
#print axioms ANNS.ChapterIII.Dynamics.CremerMeasure.quotient_null
#print axioms ANNS.ChapterIII.Dynamics.CremerMeasure.parameters_null
#print axioms ANNS.ChapterIII.Dynamics.CremerMeasure.proposition_3_15_measure
#print axioms ANNS.ChapterIII.Dynamics.CremerMeasure.universal_null
#print axioms ANNS.ChapterIII.Dynamics.CremerMeasure.universal_measure
#print axioms ANNS.ChapterIII.Dynamics.CremerMeasure.excludes_brjuno
#print axioms ANNS.ChapterIII.Dynamics.CremerMeasure.excludes_linearization
#print axioms ANNS.ChapterIII.Dynamics.CremerMeasure.denom_ge
#print axioms ANNS.ChapterIII.Dynamics.CremerMeasure.log_index
#print axioms ANNS.ChapterIII.Dynamics.CremerMeasure.constant_index
#print axioms ANNS.ChapterIII.Dynamics.CremerMeasure.polynomial_index
#print axioms ANNS.ChapterIII.Dynamics.CremerMeasure.logarithmic_bound
#print axioms ANNS.ChapterIII.Dynamics.CremerMeasure.log_squeeze
#print axioms ANNS.ChapterIII.Dynamics.CremerMeasure.root_limit
#print axioms ANNS.ChapterIII.Dynamics.CremerMeasure.diophantine_growth
#print axioms ANNS.ChapterIII.Dynamics.CremerMeasure.growth_excludes
