module

public import ANNSUedaBridge.FormalModelExample

/-! # ANNS IV.7.4 for a single degree and a single Cremer bound -/

public section

open ANNS.ChapterIII.SmallCycles

namespace ANNS.ChapterIV.Suspension.Data

/-- For a monic polynomial of degree `d`, condition (256) at one `A > 1`
suffices to construct Ueda's elliptic suspension over any marked period
in the upper half-plane. Its formal model is linear and it has no holomorphic tube. -/
theorem remark_4_7_4_fixed (d : ℕ) (A : ℝ)
    {τ μ : ℂ} (hτ : 0 < τ.im) {P : Polynomial ℂ}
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

end ANNS.ChapterIV.Suspension.Data
