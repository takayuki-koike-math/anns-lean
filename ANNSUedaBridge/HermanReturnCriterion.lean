module

public import ANNSUedaBridge.HermanReturnModel

/-! # ANNS III.3.11. A geometric criterion in terms of successive changes of period. -/

@[expose] public section
open Set Function TopologicalSpace Filter Metric
open scoped Topology Classical
namespace ANNS.ChapterIII.Dynamics
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1760000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false
namespace Herman
open Renormalization CircleKAM CircleDeg1Lift
variable {θ x y t r C : ℝ} {n m k : ℕ} {V L W : CircleDeg1Liftˣ}
  {A : ℝ ≃o ℝ} {B : ℝ → ℝ}

theorem conjugacy_number (a : RotationConjugate V θ) :
    (V:CircleDeg1Lift).translationNumber = θ := by
  obtain ⟨L,_,_,c⟩ := a
  have j : Semiconj (L:CircleDeg1Lift) (rigid θ:CircleDeg1Lift) (V:CircleDeg1Lift) := by
    intro x
    rw [rigid_apply,add_comm,c]
  exact (translationNumber_eq_of_semiconj j).symm.trans (translationNumber_translate _)

def HasChain (θ : ℝ) (V : CircleDeg1Liftˣ) : Prop :=
  ∃ (P : ℕ → CircleDeg1Liftˣ) (F : ℕ → ℂ → ℂ) (w : ℕ → ℝ) (C : ℝ),
    P 0 = V ∧ Chain θ P ∧ Estimates P F w ∧ 1 ≤ C ∧
    ∀ᶠ n in atTop, Growth C (cost θ n) (w n) (w (n+1))

theorem hasChain_of_conjugate (h : Irrational θ) (j : RotationConjugate V (alpha θ 0)) :
    HasChain θ V := by
  let P : ℕ → CircleDeg1Liftˣ := fun n => if n = 0 then V else translations θ n
  have k : P 0 = V := ite_eq_left rfl
  have q (n : ℕ) : P (n+1) = translations θ (n+1) := ite_eq_right (Nat.succ_ne_zero n)
  have e := translations_estimates h
  refine ⟨P,complexTranslations θ,height θ,1,k,⟨k.symm ▸ conjugacy_number j,?_⟩,
    ⟨e.divergent,e.hol,e.injective,?_⟩,le_rfl,Eventually.of_forall (height_growth θ)⟩
  · rintro (_|n)
    · rw [k,q,translations,alpha_succ]
      exact conjugate_step (alpha_pos h _) j
    rw [q (n+1),q n]
    exact (translations_chain h).change _
  filter_upwards [eventually_gt_atTop 0,e.real] with n hn a
  rw [show P n = translations θ n from ite_eq_right hn.ne']
  exact a

theorem hasChain_iff (h : IsHerman θ) :
    HasChain θ V ↔ RotationConjugate V (alpha θ 0) := by
  refine ⟨?_,hasChain_of_conjugate h.1⟩
  rintro ⟨P,F,w,C,rfl,a,e,p,g⟩
  exact a.linearizes h e p g

end Herman
end
end ANNS.ChapterIII.Dynamics
