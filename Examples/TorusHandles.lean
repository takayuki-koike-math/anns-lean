import ANNS.ChapterI.TorusHandleDecomposition

noncomputable section

open ANNS.TorusHeight ANNS.TorusHeight.Attach Topology

example : IsQuotientMap firstHandle.glue := firstHandle.glue_quotient
example : SmoothRectangle (coords ∘ saddle₁) := smooth_first

example {c : ℝ} (lo : 1 < c) (hi : c < 3) :
    ∃ k : ℝ, ∃ h : k < 1, ∃ g : c < 3*k, ∃ hk : 0 < k,
      IsQuotientMap (secondHandle lo h g hk).glue ∧ SmoothRectangle (coords ∘ saddle₂ lo h g hk) := by
  obtain ⟨k,hk,h,g⟩ := second_choice lo hi
  exact ⟨k,h,g,hk,(secondHandle lo h g hk).glue_quotient,smooth_second lo h g hk⟩

example (c : ℝ) (h : regularHeight c) :
    ContinuousMap.HomotopyEquiv (openLevel c) (closedLevel c) := regularInterior c h
