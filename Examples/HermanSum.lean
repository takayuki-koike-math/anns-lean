import ANNSUedaBridge.HermanStrict
open Set Filter
open ANNS.ChapterIII.Dynamics ANNS.ChapterIII.Dynamics.Herman
open ANNS.ChapterIII.Dynamics.Renormalization
noncomputable section
section
variable {θ : ℝ}
example (h : Irrational θ) : Summable (term θ) ↔ IsBrjuno θ := series_iff h
example (h : Irrational θ) (b : IsBrjuno θ) (n : ℕ) :
    phi (alpha θ n) = Real.log (alpha θ n)⁻¹ + alpha θ n * phi (alpha θ (n+1)) :=
  phi_succ h b n
example (h : IsHerman θ) (m : ℕ) :
    ∃ k : ℕ, phi (alpha θ (m+k)) ≤ Herman.height (alpha θ m) k := h.2.2 m
example (a : ℕ → ℕ) (p : ∀ i, 1 ≤ a i) :
    ∃ θ, Entries θ a := realize p
example : ∃ θ ∈ Ioo (0:ℝ) 1, Irrational θ ∧ IsBrjuno θ ∧ ¬ IsHerman θ := by
  obtain ⟨θ,u,h,b,t,_⟩ := remark_3_11_brjuno_not_herman
  exact ⟨θ,u,h,b,t⟩
example :
    {θ : ℝ | IsHerman θ} ⊂ {θ : ℝ | Irrational θ ∧ IsBrjuno θ} := herman_ssubset_brjuno
end
end
#print axioms ANNS.ChapterIII.Dynamics.Herman.phi
#print axioms ANNS.ChapterIII.Dynamics.Herman.cost
#print axioms ANNS.ChapterIII.Dynamics.Herman.irrational
#print axioms ANNS.ChapterIII.Dynamics.Herman.shift
#print axioms ANNS.ChapterIII.Dynamics.Herman.cost_pos
#print axioms ANNS.ChapterIII.Dynamics.Herman.cost_upper
#print axioms ANNS.ChapterIII.Dynamics.Herman.direct
#print axioms ANNS.ChapterIII.Dynamics.Herman.series_iff
#print axioms ANNS.ChapterIII.Dynamics.Herman.beta_shift
#print axioms ANNS.ChapterIII.Dynamics.Herman.term_shift
#print axioms ANNS.ChapterIII.Dynamics.Herman.shifted_sum
#print axioms ANNS.ChapterIII.Dynamics.Herman.brjuno_shift
#print axioms ANNS.ChapterIII.Dynamics.Herman.sum_shift
#print axioms ANNS.ChapterIII.Dynamics.Herman.phi_zero
#print axioms ANNS.ChapterIII.Dynamics.Herman.phi_eq
#print axioms ANNS.ChapterIII.Dynamics.Herman.phi_succ
#print axioms ANNS.ChapterIII.Dynamics.Herman.phi_nonneg
#print axioms ANNS.ChapterIII.Dynamics.Herman.cost_le
#print axioms ANNS.ChapterIII.Dynamics.Herman.action
#print axioms ANNS.ChapterIII.Dynamics.Herman.height
#print axioms ANNS.ChapterIII.Dynamics.Herman.ConditionH
#print axioms ANNS.ChapterIII.Dynamics.Herman.step
#print axioms ANNS.ChapterIII.Dynamics.Herman.high
#print axioms ANNS.ChapterIII.Dynamics.Herman.low
#print axioms ANNS.ChapterIII.Dynamics.Herman.gain
#print axioms ANNS.ChapterIII.Dynamics.Herman.height_ge
#print axioms ANNS.ChapterIII.Dynamics.IsHerman
#print axioms ANNS.ChapterIII.Dynamics.Herman.bounded_subsequence
#print axioms ANNS.ChapterIII.Dynamics.Herman.obstruction
#print axioms ANNS.ChapterIII.Dynamics.Herman.windows
#print axioms ANNS.ChapterIII.Dynamics.Herman.window_iff
#print axioms ANNS.ChapterIII.Dynamics.Herman.windows_closed
#print axioms ANNS.ChapterIII.Dynamics.Herman.finite_windows
#print axioms ANNS.ChapterIII.Dynamics.Herman.infinite_windows
#print axioms ANNS.ChapterIII.Dynamics.Herman.irr_of_positive
#print axioms ANNS.ChapterIII.Dynamics.Herman.entry_eq
#print axioms ANNS.ChapterIII.Dynamics.Herman.Entries
#print axioms ANNS.ChapterIII.Dynamics.Herman.realize
#print axioms ANNS.ChapterIII.Dynamics.Herman.Entries.lower
#print axioms ANNS.ChapterIII.Dynamics.Herman.Entries.upper
#print axioms ANNS.ChapterIII.Dynamics.Herman.Entries.log_lower
#print axioms ANNS.ChapterIII.Dynamics.Herman.Entries.log_upper
#print axioms ANNS.ChapterIII.Dynamics.Herman.gauss_pair
#print axioms ANNS.ChapterIII.Dynamics.Herman.beta_pair
#print axioms ANNS.ChapterIII.Dynamics.Herman.geometric_pair
#print axioms ANNS.ChapterIII.Dynamics.Herman.beta_total
#print axioms ANNS.ChapterIII.Dynamics.Herman.Tempered
#print axioms ANNS.ChapterIII.Dynamics.Herman.Tempered.shifted
#print axioms ANNS.ChapterIII.Dynamics.Herman.Tempered.bound
#print axioms ANNS.ChapterIII.Dynamics.Herman.Tempered.series
#print axioms ANNS.ChapterIII.Dynamics.Herman.Tempered.brjuno
#print axioms ANNS.ChapterIII.Dynamics.Herman.Tempered.phi_bound
#print axioms ANNS.ChapterIII.Dynamics.Herman.Tempered.all_bounds
#print axioms ANNS.ChapterIII.Dynamics.Herman.ceil_log
#print axioms ANNS.ChapterIII.Dynamics.Herman.Entries.exponential
#print axioms ANNS.ChapterIII.Dynamics.Herman.rapid
#print axioms ANNS.ChapterIII.Dynamics.Herman.rapid_pos
#print axioms ANNS.ChapterIII.Dynamics.Herman.Entries.rapid_tempered
#print axioms ANNS.ChapterIII.Dynamics.Herman.Entries.rapid_height
#print axioms ANNS.ChapterIII.Dynamics.Herman.Entries.rapid_not_herman
#print axioms ANNS.ChapterIII.Dynamics.remark_3_11_brjuno_not_herman
#print axioms ANNS.ChapterIII.Dynamics.herman_ssubset_brjuno
