module

public import ANNSUedaBridge.HermanCycleConclusion

/-! # ANNS III.3.11. Restoring the integer part without changing strip bounds. -/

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
open Brjuno Renormalization
variable {θ x y z D C A B R r s t u v w L : ℝ} {m n k i j N : ℕ}
open CircleKAM CircleDeg1Lift Complex
variable {V W U : CircleDeg1Liftˣ} {F G H J : ℂ → ℂ} {a b d h ξ ζ : ℂ} {q p : ℕ}
  {f : ℕ → ℂ → ℂ} {ν : ℕ → ℝ}
theorem BoundedLift.add_int (b : BoundedLift V F θ R) (m : ℤ) :
    BoundedLift (rigid m * V) (fun z => (m:ℂ)+F z) (m+θ) R := by
  refine ⟨⟨b.pos,fun z h => analyticAt_const.add (b.hol z h),
    fun _ h _ l e => b.inj h l (add_left_cancel e),fun x => ?_,?_⟩,?_⟩
  · rw [b.real,Units.val_mul,CircleDeg1Lift.mul_apply,rigid_apply,ofReal_add,ofReal_intCast]
  · rw [Units.val_mul,rigid,lemma_3_2_integer_shift,b.number]
  intro z hz
  rw [ofReal_add,ofReal_intCast,add_left_comm z (m:ℂ),add_sub_add_left_eq_sub]
  exact b.bound z hz

theorem remove_integer (m : ℤ) (c : RotationConjugate (rigid m * V) ((m:ℝ)+θ)) :
    RotationConjugate V θ := by
  obtain ⟨L,u,v,e⟩ := c
  refine ⟨L,u,v,fun x => ?_⟩
  specialize e x
  rw [Units.val_mul,CircleDeg1Lift.mul_apply,rigid_apply,add_comm (m:ℝ) θ,
    ← add_assoc,map_add_int] at e
  linarith
end Herman
end
end ANNS.ChapterIII.Dynamics
