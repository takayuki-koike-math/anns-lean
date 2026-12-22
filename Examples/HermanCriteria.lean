import ANNSUedaBridge.HermanOptimal
open Set
open ANNS.ChapterIII.Dynamics ANNS.ChapterIII.Dynamics.Herman ANNS.ChapterIII.Dynamics.CircleKAM
open ANNS.ChapterIII.SmallCycles
noncomputable section
section
variable {θ r : ℝ}

example (h : Irrational θ) (p : 0 < r) : LocalOnStrip θ r ↔ IsBrjuno θ :=
  remark_3_11_local_iff h p

example (p : 0 < r) (h : Irrational θ) (l : LocalOnStrip θ r) :
    Summable (fun n : ℕ => Real.log (Brjuno.denoms θ (n+2)) / Brjuno.denoms θ (n+1)) :=
  (remark_3_11_equation_255 h p).mp l

example (p : 0 < r) (h : Irrational θ) (b : Quadratic.Linearizable θ) :
    LocalOnStrip θ r := (remark_3_11_quadratic h p).mpr b

example (p : 0 < r) (h : Irrational θ) (l : LocalOnStrip θ r) {f : ℂ → ℂ}
    (a : AnalyticAt ℂ f 0) (z : f 0 = 0) (d : deriv f 0 = rot θ) :
    ∃ g, Linearizing f (rot θ) g :=
  (remark_3_11_all_germs h p).mp l f a z d

example (θ : ℝ) : GloballyLinearizable θ ↔ IsHerman θ :=
  remark_3_11_global_class θ

example (h : Irrational θ) (o : ¬ IsHerman θ) :
    ∃ (g : Circle ≃ₜ Circle) (p : PreservesUnitOrientation g),
      Collar.RealAnalytic g p ∧ unitRotationNumber p = θ ∧ ¬ HasTrace g := by
  obtain ⟨g,p,a,w,q,_⟩ := remark_3_11_global_failure h o
  exact ⟨g,p,a,w,q⟩

example (p : 0 < r) :
    {θ : ℝ | GloballyLinearizable θ} ⊂ {θ | Irrational θ ∧ LocalOnStrip θ r} :=
  (remark_3_11_optimal p).2.2.2
end
end
#print axioms ANNS.ChapterIII.Dynamics.remark_3_11_local_iff
#print axioms ANNS.ChapterIII.Dynamics.remark_3_11_wide_iff
#print axioms ANNS.ChapterIII.Dynamics.remark_3_11_no_trace_iff
#print axioms ANNS.ChapterIII.Dynamics.remark_3_11_local_counterexample
#print axioms ANNS.ChapterIII.Dynamics.remark_3_11_global_iff
#print axioms ANNS.ChapterIII.Dynamics.remark_3_11_global_trace_iff
#print axioms ANNS.ChapterIII.Dynamics.remark_3_11_global_failure
#print axioms ANNS.ChapterIII.Dynamics.remark_3_11_equation_255
#print axioms ANNS.ChapterIII.Dynamics.remark_3_11_quadratic
#print axioms ANNS.ChapterIII.Dynamics.remark_3_11_all_germs
#print axioms ANNS.ChapterIII.Dynamics.remark_3_11_width_independent
#print axioms ANNS.ChapterIII.Dynamics.remark_3_11_separation
#print axioms ANNS.ChapterIII.Dynamics.Herman.GloballyLinearizable.irrational
#print axioms ANNS.ChapterIII.Dynamics.remark_3_11_global_class
#print axioms ANNS.ChapterIII.Dynamics.remark_3_11_global_class_trace
#print axioms ANNS.ChapterIII.Dynamics.remark_3_11_optimal
