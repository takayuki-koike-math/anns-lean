import ANNSUedaBridge.HermanVisitShrink
open Set Filter Function Metric
open scoped Topology
open ANNS.ChapterIII.Dynamics ANNS.ChapterIII.Dynamics.Herman
open ANNS.ChapterIII.Dynamics.Renormalization
noncomputable section
section
variable {θ x D R : ℝ} {n k : ℕ}

example (h : Irrational θ) (a : Above θ x) :
    IsBrjuno θ ∧ ∀ n, phi (alpha θ n) ≤ scan θ x n + 4 :=
  ⟨a.brjuno h,a.bound h⟩

example (h : Irrational θ) (p : 0 ≤ x) :
    ¬ IsHerman θ ↔ ∃ m, Visits (alpha θ m) x := visits_iff h p

example (h : Irrational θ) (o : ¬ IsBrjuno θ) (p : 1 ≤ D) :
    ∃ w, Schedule θ D R w := non_brjuno_schedule h o p R

example (h : Irrational θ) (o : ¬ IsHerman θ) (p : 1 ≤ D) :
    ∀ N : ℕ, ∃ m ≥ N, ∃ w, Schedule (alpha θ m) D R w := non_herman_schedule h o p R

example (h : Irrational θ) (l : n < k) :
    shrink (alpha θ n)⁻¹ * ceiling θ (n+1) k ≤ ceiling θ n k := shrink_ceiling h l
end
end
#print axioms ANNS.ChapterIII.Dynamics.Herman.exp_gap
#print axioms ANNS.ChapterIII.Dynamics.Herman.action_gap
#print axioms ANNS.ChapterIII.Dynamics.Herman.scan
#print axioms ANNS.ChapterIII.Dynamics.Herman.scan_zero
#print axioms ANNS.ChapterIII.Dynamics.Herman.scan_gain
#print axioms ANNS.ChapterIII.Dynamics.Herman.scan_start
#print axioms ANNS.ChapterIII.Dynamics.Herman.scan_gap
#print axioms ANNS.ChapterIII.Dynamics.Herman.cost_shift
#print axioms ANNS.ChapterIII.Dynamics.Herman.scan_shift
#print axioms ANNS.ChapterIII.Dynamics.Herman.scan_later
#print axioms ANNS.ChapterIII.Dynamics.Herman.Above
#print axioms ANNS.ChapterIII.Dynamics.Herman.Above.tail
#print axioms ANNS.ChapterIII.Dynamics.Herman.Above.cancel
#print axioms ANNS.ChapterIII.Dynamics.Herman.Above.telescope
#print axioms ANNS.ChapterIII.Dynamics.Herman.Above.partial_sum
#print axioms ANNS.ChapterIII.Dynamics.Herman.Above.brjuno
#print axioms ANNS.ChapterIII.Dynamics.Herman.Above.bound
#print axioms ANNS.ChapterIII.Dynamics.Herman.Visits
#print axioms ANNS.ChapterIII.Dynamics.Herman.of_tail
#print axioms ANNS.ChapterIII.Dynamics.Herman.no_visits
#print axioms ANNS.ChapterIII.Dynamics.Herman.not_brjuno_visits
#print axioms ANNS.ChapterIII.Dynamics.Herman.stays_above
#print axioms ANNS.ChapterIII.Dynamics.Herman.caught_no_visits
#print axioms ANNS.ChapterIII.Dynamics.Herman.no_visits_bound
#print axioms ANNS.ChapterIII.Dynamics.Herman.comparison
#print axioms ANNS.ChapterIII.Dynamics.Herman.catch_after
#print axioms ANNS.ChapterIII.Dynamics.Herman.no_visits_of_herman
#print axioms ANNS.ChapterIII.Dynamics.Herman.not_herman_visits
#print axioms ANNS.ChapterIII.Dynamics.Herman.visits_iff
#print axioms ANNS.ChapterIII.Dynamics.Herman.Room
#print axioms ANNS.ChapterIII.Dynamics.Herman.radius
#print axioms ANNS.ChapterIII.Dynamics.Herman.radius_lower
#print axioms ANNS.ChapterIII.Dynamics.Herman.radius_large
#print axioms ANNS.ChapterIII.Dynamics.Herman.radius_div
#print axioms ANNS.ChapterIII.Dynamics.Herman.low_scale
#print axioms ANNS.ChapterIII.Dynamics.Herman.low_ratio
#print axioms ANNS.ChapterIII.Dynamics.Herman.log_margin
#print axioms ANNS.ChapterIII.Dynamics.Herman.scan_min
#print axioms ANNS.ChapterIII.Dynamics.Herman.scan_log
#print axioms ANNS.ChapterIII.Dynamics.Herman.room
#print axioms ANNS.ChapterIII.Dynamics.Herman.Schedule
#print axioms ANNS.ChapterIII.Dynamics.Herman.Visits.schedule
#print axioms ANNS.ChapterIII.Dynamics.Herman.non_brjuno_schedule
#print axioms ANNS.ChapterIII.Dynamics.Herman.non_herman_schedule
#print axioms ANNS.ChapterIII.Dynamics.Herman.shrink
#print axioms ANNS.ChapterIII.Dynamics.Herman.shrink_pos
#print axioms ANNS.ChapterIII.Dynamics.Herman.shrink_weight
#print axioms ANNS.ChapterIII.Dynamics.Herman.ceiling
#print axioms ANNS.ChapterIII.Dynamics.Herman.ceiling_at
#print axioms ANNS.ChapterIII.Dynamics.Herman.ceiling_pos
#print axioms ANNS.ChapterIII.Dynamics.Herman.ceiling_small
#print axioms ANNS.ChapterIII.Dynamics.Herman.shrink_ceiling
#print axioms ANNS.ChapterIII.Dynamics.Herman.ceiling_vanish
