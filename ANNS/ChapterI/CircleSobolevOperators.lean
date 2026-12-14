module

public import ANNS.ChapterI.CircleSobolevMultipliers
public import ANNS.ChapterI.CircleSobolevDerivatives
public import ANNS.ChapterI.CompactInterpolation

/-! # Variable-coefficient differential operators on the circle Sobolev scale

The finite sum of extended multiplication and differentiation agrees on
the dense smooth subspace with the actual periodic differential expression.
Separating the highest-order coefficient leaves an operator one order lower.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
open Set Function Topology MeasureTheory
open scoped lp ContDiff Classical

namespace ANNS.CircleSobolev

theorem lower_smooth {k l : ℕ} (hkl : k ≤ l) (f : smoothCircle) :
    lower hkl (smoothFourierLM l f)=smoothFourierLM k f := by
  apply coefficient_injective k
  funext n
  rw [lower_coefficient,smoothFourierLM_coefficient,smoothFourierLM_coefficient]

def sobolevOperator (k m : ℕ) (a : Fin (m+1) → smoothCircle) : Space (k+m) →L[ℂ] Space k :=
  ∑ j : Fin (m+1),(multiplier k (a j)).comp
    ((derivative k j.val).comp (lower (Nat.add_le_add_left (Nat.le_of_lt_succ j.isLt) k)))

theorem sobolevOperator_smooth (k m : ℕ) (a : Fin (m+1) → smoothCircle) (f : smoothCircle) :
    sobolevOperator k m a (smoothFourierLM (k+m) f)=smoothFourierLM k (smoothOperator m a f) := by
  simp only [sobolevOperator,sum_apply,ContinuousLinearMap.comp_apply,lower_smooth,
    derivative_smooth,multiplier_smooth,smoothOperator,LinearMap.sum_apply,LinearMap.comp_apply,map_sum]
  rfl

theorem sobolevOperator_lower {k l : ℕ} (hkl : k ≤ l) (m : ℕ)
    (a : Fin (m+1) → smoothCircle) (u : Space (l+m)) :
    lower hkl (sobolevOperator l m a u)=
      sobolevOperator k m a (lower (Nat.add_le_add_right hkl m) u) := by
  refine (smoothFourierLM_dense (l+m)).induction ?_ (isClosed_eq (by fun_prop) (by fun_prop)) u
  rintro _ ⟨f,rfl⟩
  rw [sobolevOperator_smooth,lower_smooth,lower_smooth,sobolevOperator_smooth]

theorem sobolevOperator_top (k m : ℕ) (a : Fin (m+2) → smoothCircle) (u : Space (k+(m+1))) :
    sobolevOperator k (m+1) a u=
      sobolevOperator k m (fun j ↦ a j.castSucc) (lower (Nat.le_succ (k+m)) u)+
        multiplier k (a (Fin.last (m+1))) (derivative k (m+1) u) := by
  refine (smoothFourierLM_dense (k+(m+1))).induction ?_ (isClosed_eq (by fun_prop) (by fun_prop)) u
  rintro _ ⟨f,rfl⟩
  have hl : lower (Nat.le_succ (k+m)) (smoothFourierLM (k+(m+1)) f)=smoothFourierLM (k+m) f := by
    convert lower_smooth (Nat.le_succ (k+m)) f using 1
  rw [sobolevOperator_smooth,hl,sobolevOperator_smooth,derivative_smooth,multiplier_smooth,← map_add]
  congr 1
  simp only [smoothOperator,LinearMap.sum_apply,LinearMap.comp_apply]
  rw [Fin.sum_univ_castSucc]
  rfl

theorem intermediate_norm_bound (k m : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ,0 < C ∧ ∀ u : Space (k+(m+1)),
      ‖lower (Nat.le_succ (k+m)) u‖ ≤ ε*‖u‖+C*‖lower (Nat.le_add_right k (m+1)) u‖ := by
  obtain ⟨C,hC,hb⟩ := CompactInterpolation.ehrling
    (V := Space (k+(m+1))) (W := Space (k+m)) (H := Space k)
    (lower (k := k+m) (l := k+(m+1)) (Nat.le_succ (k+m)))
    (lower (k := k) (l := k+m) (Nat.le_add_right k m))
    (lower_compact (Nat.lt_succ_self (k+m))) (lower_injective _) hε
  refine ⟨C,hC,?_⟩
  intro u
  have H := hb u
  change ‖lower (Nat.le_succ (k+m)) u‖ ≤ ε*‖u‖+
    C*‖lower (Nat.le_add_right k m) (lower (Nat.le_succ (k+m)) u)‖ at H
  rw [lower_trans] at H
  exact H

end ANNS.CircleSobolev
