module

public import ANNSUedaBridge.HermanRowsCriterion

/-! # ANNS III.3.11. Integer shifts of analytic lifts and their translation numbers. -/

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
open Renormalization Complex
open scoped ComplexConjugate
variable {A H M N r u v y x : ℝ} {z w a b c d : ℂ}
  {F G J U : ℂ → ℂ} {f g h : ℝ → ℂ}
open CircleDeg1Lift CircleKAM
variable {T : CircleDeg1Liftˣ} {θ : ℝ}

theorem change_number (T : CircleDeg1Liftˣ) (m : ℤ) :
    ((rigid m * T:CircleDeg1Liftˣ):CircleDeg1Lift).translationNumber =
      (m:ℝ)+(T:CircleDeg1Lift).translationNumber := by
  have h : Commute (rigid m:CircleDeg1Lift) (T:CircleDeg1Lift) :=
    commute_iff_commute.mpr (commute_int_add _ m).symm
  rw [Units.val_mul,translationNumber_mul_of_commute h,rigid,
    translationNumber_translate]

theorem normalize_lift (a : Wide T F θ r) :
    Wide (rigid (↑(-⌊θ⌋):ℝ) * T) (fun z => (↑(-⌊θ⌋):ℂ) + F z) (alpha θ 0) r := by
  refine ⟨a.pos,fun z h => analyticAt_const.add (a.hol z h),
    fun _ h _ l e => a.inj h l (add_left_cancel e),fun x => ?_,?_⟩
  · rw [a.real,Units.val_mul,mul_apply,rigid_apply,ofReal_add,ofReal_intCast]
  rw [change_number,a.number,alpha_zero,Int.fract,Int.cast_neg]
  ring

theorem undo_normalization (p : RotationConjugate (rigid (↑(-⌊θ⌋):ℝ) * T) (alpha θ 0)) :
    RotationConjugate T θ := by
  obtain ⟨L,a,b,j⟩ := p
  refine ⟨L,a,b,fun x => ?_⟩
  have h := j x
  rw [Units.val_mul,mul_apply,rigid_apply,alpha_zero,Int.fract,← add_sub_assoc,
    map_sub_int,Int.cast_neg] at h
  linarith
end Herman
end
end ANNS.ChapterIII.Dynamics
