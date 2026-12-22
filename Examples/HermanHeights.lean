import ANNSUedaBridge.HermanTailCriterion
open Set Function Filter
open ANNS.ChapterIII.Dynamics ANNS.ChapterIII.Dynamics.CircleKAM
open ANNS.ChapterIII.Dynamics.Herman ANNS.ChapterIII.Dynamics.Renormalization
noncomputable section
section
variable {θ C L r s : ℝ} {w : ℕ → ℝ}
example (p : 1 ≤ C) (l : r ≤ L+C) (b : Real.exp (r/C) ≤ C*s) :
    Growth C L r s := Growth.of_low p l b

example (p : 1 ≤ C) (z : 0 ≤ L) (l : L+C ≤ r)
    (b : Real.exp L * (r-L-C+1) ≤ s) :
    Growth C L r s := Growth.of_high p z l b

example (θ : ℝ) (n : ℕ) :
    Growth 1 (cost θ n) (Herman.height θ n) (Herman.height θ (n+1)) := height_growth θ n

example (h : IsHerman θ) (l : Tendsto w atTop atTop) (p : 1 ≤ C)
    (g : ∀ᶠ n in atTop, Growth C (cost θ n) (w n) (w (n+1))) (M : ℝ) (N : ℕ) :
    ∃ n ≥ N, M * (1 + phi (alpha θ n)) ≤ w n := width_overtakes h l p g M N

example {V : ℕ → CircleDeg1Liftˣ} {F : ℕ → ℂ → ℂ}
    (h : IsHerman θ) (l : Tendsto w atTop atTop) (p : 1 ≤ C)
    (g : ∀ᶠ n in atTop, Growth C (cost θ n) (w n) (w (n+1)))
    (f : ∀ᶠ n in atTop, Wide (V n) (F n) (alpha θ n) (w n)) :
    ∃ᶠ n in atTop, RotationConjugate (V n) (alpha θ n) :=
  conjugacies_frequently h l p g f
end
end
#print axioms ANNS.ChapterIII.Dynamics.Herman.Growth
#print axioms ANNS.ChapterIII.Dynamics.Herman.Allowance
#print axioms ANNS.ChapterIII.Dynamics.Herman.allowance
#print axioms ANNS.ChapterIII.Dynamics.Herman.Allowance.positive
#print axioms ANNS.ChapterIII.Dynamics.Herman.action_le_exp
#print axioms ANNS.ChapterIII.Dynamics.Herman.Growth.affine
#print axioms ANNS.ChapterIII.Dynamics.Herman.Growth.exponential
#print axioms ANNS.ChapterIII.Dynamics.Herman.excess
#print axioms ANNS.ChapterIII.Dynamics.Herman.excess_le
#print axioms ANNS.ChapterIII.Dynamics.Herman.excess_ge
#print axioms ANNS.ChapterIII.Dynamics.Herman.excess_next
#print axioms ANNS.ChapterIII.Dynamics.Herman.Growth.step
#print axioms ANNS.ChapterIII.Dynamics.Herman.width_dominates_height
#print axioms ANNS.ChapterIII.Dynamics.Herman.width_overtakes
#print axioms ANNS.ChapterIII.Dynamics.Herman.threshold_frequently
#print axioms ANNS.ChapterIII.Dynamics.Herman.conjugacies_frequently
#print axioms ANNS.ChapterIII.Dynamics.Herman.Growth.of_low
#print axioms ANNS.ChapterIII.Dynamics.Herman.Growth.of_high
#print axioms ANNS.ChapterIII.Dynamics.Herman.height_growth
#print axioms ANNS.ChapterIII.Dynamics.Herman.escape_criterion
#print axioms ANNS.ChapterIII.Dynamics.remark_3_11_tail
