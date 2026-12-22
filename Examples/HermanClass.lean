import ANNSUedaBridge.HermanHierarchy
open Set ANNS.ChapterI
open ANNS.ChapterIII.Dynamics ANNS.ChapterIII.Dynamics.Herman
noncomputable section
section
variable {θ : ℝ}
example (h : Diophantine θ) : IsHerman θ := isHerman_of_diophantine h
example (h : Irrational θ) (a : IsAlgebraic ℤ θ) : IsHerman θ :=
  isHerman_of_diophantine (diophantine_of_algebraic_irrational h a)
example (e : Entries θ squareEntries) : IsHerman θ ∧ ¬ Diophantine θ :=
  ⟨e.sq_herman,e.sq_not_diophantine⟩
example : ∃ θ ∈ Ioo (0:ℝ) 1, IsHerman θ ∧ ¬ Diophantine θ := by
  obtain ⟨θ,s,h,p,_⟩ := remark_3_11_herman_not_diophantine
  exact ⟨θ,s,h,p⟩
example :
    {θ : ℝ | Diophantine θ} ⊂ {θ : ℝ | IsHerman θ} ∧
    {θ : ℝ | IsHerman θ} ⊂ {θ : ℝ | Irrational θ ∧ IsBrjuno θ} :=
  remark_3_11_arithmetic
end
end
#print axioms ANNS.ChapterIII.Dynamics.Herman.size
#print axioms ANNS.ChapterIII.Dynamics.Herman.total_one
#print axioms ANNS.ChapterIII.Dynamics.Herman.size_four
#print axioms ANNS.ChapterIII.Dynamics.Herman.size_pos
#print axioms ANNS.ChapterIII.Dynamics.Herman.size_step
#print axioms ANNS.ChapterIII.Dynamics.Herman.size_shift
#print axioms ANNS.ChapterIII.Dynamics.Herman.size_control
#print axioms ANNS.ChapterIII.Dynamics.Herman.roots
#print axioms ANNS.ChapterIII.Dynamics.Herman.root_sum
#print axioms ANNS.ChapterIII.Dynamics.Herman.root_log
#print axioms ANNS.ChapterIII.Dynamics.Herman.term_control
#print axioms ANNS.ChapterIII.Dynamics.Herman.phi_control
#print axioms ANNS.ChapterIII.Dynamics.Herman.exp_tangent
#print axioms ANNS.ChapterIII.Dynamics.Herman.tangent_bound
#print axioms ANNS.ChapterIII.Dynamics.Herman.linear_gain
#print axioms ANNS.ChapterIII.Dynamics.Herman.cap_factor
#print axioms ANNS.ChapterIII.Dynamics.Herman.ratio_gain
#print axioms ANNS.ChapterIII.Dynamics.Herman.cost_pair
#print axioms ANNS.ChapterIII.Dynamics.Herman.factor
#print axioms ANNS.ChapterIII.Dynamics.Herman.factor_one
#print axioms ANNS.ChapterIII.Dynamics.Herman.factor_pair
#print axioms ANNS.ChapterIII.Dynamics.Herman.quotient
#print axioms ANNS.ChapterIII.Dynamics.Herman.quotient_pos
#print axioms ANNS.ChapterIII.Dynamics.Herman.quotient_step
#print axioms ANNS.ChapterIII.Dynamics.Herman.quotient_pair
#print axioms ANNS.ChapterIII.Dynamics.Herman.quotient_large
#print axioms ANNS.ChapterIII.Dynamics.isHerman_of_diophantine
#print axioms ANNS.ChapterIII.Dynamics.Herman.power
#print axioms ANNS.ChapterIII.Dynamics.Herman.power_lower
#print axioms ANNS.ChapterIII.Dynamics.Herman.power_large
#print axioms ANNS.ChapterIII.Dynamics.Herman.power_pos
#print axioms ANNS.ChapterIII.Dynamics.Herman.squareEntries
#print axioms ANNS.ChapterIII.Dynamics.Herman.square_pos
#print axioms ANNS.ChapterIII.Dynamics.Herman.Entries.cost_sq
#print axioms ANNS.ChapterIII.Dynamics.Herman.sq_exp
#print axioms ANNS.ChapterIII.Dynamics.Herman.Entries.sq_tempered
#print axioms ANNS.ChapterIII.Dynamics.Herman.Entries.sq_size
#print axioms ANNS.ChapterIII.Dynamics.Herman.Entries.sq_size_next
#print axioms ANNS.ChapterIII.Dynamics.Herman.Entries.sq_not_diophantine
#print axioms ANNS.ChapterIII.Dynamics.Herman.growth_of_below
#print axioms ANNS.ChapterIII.Dynamics.Herman.power_log
#print axioms ANNS.ChapterIII.Dynamics.Herman.growth_compare
#print axioms ANNS.ChapterIII.Dynamics.Herman.Entries.sq_upper
#print axioms ANNS.ChapterIII.Dynamics.Herman.Entries.sq_herman
#print axioms ANNS.ChapterIII.Dynamics.remark_3_11_herman_not_diophantine
#print axioms ANNS.ChapterIII.Dynamics.diophantine_ssubset_herman
#print axioms ANNS.ChapterIII.Dynamics.remark_3_11_arithmetic
