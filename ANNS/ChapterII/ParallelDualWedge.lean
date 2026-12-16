module

public import ANNS.ChapterI.ExteriorPairing

/-! # ANNS II.3.65, II.3.73, II.3.83. The contracted wedge is determined by the pointwise pairing on every tuple. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000



namespace ANNS.ChapterII.LocalDeRham.LinearPull

open ExteriorPairing


theorem wedge_ext {E V W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace ℂ V] [IsScalarTower ℝ ℂ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedSpace ℂ W] [IsScalarTower ℝ ℂ W]
    {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (a : Form E V ι) (b : Form E W ι)
    (u : Form E (V →L[ℂ] ℂ) κ) (v : Form E (W →L[ℂ] ℂ) κ)
    (h : ∀ x y, u y (a x) = v y (b x)) (t : ι ⊕ κ → E) :
    wedgeAlgebraic a u t = wedgeAlgebraic b v t := by
  classical
  rw [← coefficient_eq_wedge,← coefficient_eq_wedge]
  simp only [coefficient,sum_apply,smul_apply,ContinuousLinearMap.bilinearComp_apply,
    ContinuousLinearMap.apply_apply,evaluate]
  apply Finset.sum_congr rfl
  intro σ _
  exact congrArg (fun z : ℂ ↦ Equiv.Perm.sign σ.out • z)
    (h (fun i ↦ t (σ.out (Sum.inl i))) (fun j ↦ t (σ.out (Sum.inr j))))

end ANNS.ChapterII.LocalDeRham.LinearPull
