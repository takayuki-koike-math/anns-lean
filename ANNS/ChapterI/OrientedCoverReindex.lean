module

public import ANNS.ChapterI.OrientedAtlasIntegration

/-! # Reindexing an oriented smooth cover -/

@[expose] public section
noncomputable section

namespace ANNS.OrientedAtlasIntegral.OrientedCover

variable {E M I J : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M]
    {c : I → OpenPartialHomeomorph M E} {d : J → OpenPartialHomeomorph M E}

theorem reindex (O : OrientedCover c) (e : J ≃ I) (h : ∀ j,d j=c (e j)) : OrientedCover d where
  smooth j := by rw [h]; exact O.smooth _
  covers x := by
    obtain ⟨i,hi⟩ := O.covers x
    refine ⟨e.symm i,?_⟩
    rw [h,Equiv.apply_symm_apply]
    exact hi
  positive i j y hy := by
    simp only [h] at hy ⊢
    exact O.positive _ _ y hy

end ANNS.OrientedAtlasIntegral.OrientedCover
