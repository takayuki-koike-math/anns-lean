import ANNSUedaBridge.FrameReturn

open ANNS.ChapterIII.SmallCycles ANNS.ChapterIV.Suspension

-- ANNS IV.7.4 from III.3.14 at one fixed (d,A), with no universal angle condition.
example {τ μ : ℂ} (hτ : 0 < τ.im) {P : Polynomial ℂ} {d : ℕ} {A : ℝ}
    (hp : Normalized P d μ) (hu : ‖μ‖ = 1) (hm : Aperiodic μ)
    (ha : 1 < A) (hc : Cremer d A μ) :
    ∃ S : Data, S.τ = τ ∧ S.μ = μ ∧ (S.f : ℂ → ℂ) = value P ∧ S.FormalExample := by
  obtain ⟨G,he,hμ⟩ := hp.germ hu
  obtain ⟨c,hs,_⟩ := (proposition_3_14 hp hu hm ha hc).1
  let S : Data := ⟨τ,hτ,G⟩
  refine ⟨S,rfl,hμ,he,Data.CremerSuspension.formalExample ?_⟩
  refine S.cremer_suspension ?_ ?_ (c := c) ?_
  · exact (congrArg norm hμ).trans hu
  · change Aperiodic G.multiplier
    rwa [hμ]
  · change Small G.e c
    rwa [he]
