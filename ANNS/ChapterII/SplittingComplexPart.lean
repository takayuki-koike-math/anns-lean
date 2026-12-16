module

public import ANNS.ChapterII.SplittingContinuous

/-! # ANNS II.3.108(ii). Complex-linear part of a real right inverse

The real splitting of I.8.5 need not preserve multiplication by i.
The intrinsic projection A ↦ (A − i A i)/2 does, and it remains a
right inverse to a complex-linear quotient.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 65536

open Set Function TopologicalSpace Filter Topology Bundle
open scoped ContDiff Manifold

namespace ANNS.ChapterII.Splitting

open Complex

section Algebra

variable (B : Type*) [AddCommGroup B] [TopologicalSpace B]
    [Module ℂ B] [Module ℝ B] [IsScalarTower ℝ ℂ B] [ContinuousSMul ℂ B]

omit [TopologicalSpace B] [ContinuousSMul ℂ B] in
theorem ofReal_act (r : ℝ) (x : B) : (r : ℂ) • x = r • x := by
  rw [show (r : ℂ) = r • (1 : ℂ) from (by rw [Complex.real_smul,mul_one]),
    smul_assoc,one_smul]

def J : B →L[ℝ] B where
  toFun x := I • x
  map_add' x y := smul_add _ _ _
  map_smul' a x := by
    rw [RingHom.id_apply,← ofReal_act B,← ofReal_act B,smul_comm]
  cont := continuous_const.smul continuous_id

variable {V W : Type*}
    [AddCommGroup V] [TopologicalSpace V] [Module ℂ V] [Module ℝ V]
    [IsScalarTower ℝ ℂ V] [ContinuousSMul ℂ V]
    [AddCommGroup W] [TopologicalSpace W] [Module ℂ W] [Module ℝ W]
    [IsScalarTower ℝ ℂ W] [ContinuousSMul ℂ W]
    [IsTopologicalAddGroup W] [ContinuousSMul ℝ W]

def project (a : V →L[ℝ] W) : V →L[ℝ] W :=
  (2 : ℝ)⁻¹ • (a - (J W).comp (a.comp (J V)))

theorem project_apply (a : V →L[ℝ] W) (x : V) :
    project a x = (2 : ℝ)⁻¹ • (a x - I • a (I • x)) := rfl

theorem project_I (a : V →L[ℝ] W) (x : V) : project a (I • x) = I • project a x := by
  rw [project_apply,project_apply,smul_smul,I_mul_I,neg_one_smul,map_neg,smul_neg,sub_neg_eq_add,
    ← ofReal_act W,← ofReal_act W,smul_comm I,smul_sub,smul_smul,I_mul_I,neg_one_smul,sub_neg_eq_add,
    add_comm]

def complexPart (a : V →L[ℝ] W) : V →L[ℂ] W where
  toFun := project a
  map_add' := map_add _
  map_smul' z x := by
    rw [RingHom.id_apply,← Complex.re_add_im z,add_smul,add_smul,mul_smul,mul_smul]
    simp only [ofReal_act,map_add,map_smul,project_I]
  cont := (project a).continuous

theorem complexPart_real (a : V →L[ℝ] W) :
    (complexPart a).restrictScalars ℝ = project a := rfl

theorem complexPart_right (b : W →L[ℂ] V) (a : V →L[ℝ] W)
    (h : ∀ x, b (a x) = x) (x : V) : b (complexPart a x) = x := by
  change b (project a x) = _
  rw [project_apply,← ofReal_act W,map_smul,map_sub,map_smul,h,h,smul_smul,I_mul_I,
    neg_one_smul,sub_neg_eq_add,← two_smul ℂ,smul_smul]
  simp

end Algebra

theorem project_smooth {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F] [NormedAddCommGroup G] [NormedSpace ℂ G]
    [NormedSpace ℝ G] [IsScalarTower ℝ ℂ G] :
    ContDiff ℝ ∞ (project (V := F) (W := G)) :=
  (contDiff_id.sub (contDiff_const.clm_comp
    (contDiff_id.clm_comp contDiff_const))).const_smul _

end ANNS.ChapterII.Splitting
