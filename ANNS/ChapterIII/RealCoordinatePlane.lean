module

public import ANNS.ChapterIII.PluriharmonicAt

/-! # ANNS III.2.76. The real coordinate space of ℂⁿ, with the first n entries real and the last n imaginary. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 950000
namespace ANNS.ChapterIII.Pluriharmonic.Metrics

open Complex ComplexTangent Wirtinger Levi Filter Set Metric
open scoped Topology ContDiff ComplexConjugate Classical

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {f g : E → ℂ} {x : E} {U : Set E} {n m : ℕ}

abbrev RealModel (n : ℕ) := Fin (n+n) → ℝ

def assemble (n : ℕ) : RealModel n ≃ₗ[ℝ] H n where
  toFun x i := (x (i.castAdd n) : ℂ) + (x (Fin.natAdd n i) : ℂ) * I
  invFun z := Fin.append (fun i ↦ (z i).re) (fun i ↦ (z i).im)
  left_inv x := by
    funext i
    refine Fin.addCases ?_ ?_ i
    · intro j
      simp
    intro j
    simp only [Fin.append_right]
    simp
  right_inv z := by
    funext i
    simp only [Fin.append_left,Fin.append_right,Complex.re_add_im]
  map_add' x y := by
    funext i
    simp only [Pi.add_apply,ofReal_add]
    ring
  map_smul' a x := by
    funext i
    simp only [Pi.smul_apply,smul_eq_mul,ofReal_mul,RingHom.id_apply,real_smul]
    ring

def join (n : ℕ) : RealModel n ≃L[ℝ] H n := (assemble n).toContinuousLinearEquiv

theorem join_apply (x : RealModel n) (i : Fin n) :
    join n x i = (x (i.castAdd n) : ℂ) + (x (Fin.natAdd n i) : ℂ) * I := rfl

theorem real_basis (i : Fin n) :
    join n (Pi.single (i.castAdd n) 1) = OneOne.e i := by
  funext j
  have h : Fin.natAdd n j ≠ i.castAdd n := by
    intro e
    have he : n + j.val = i.val := congrArg Fin.val e
    omega
  have hx : j.castAdd n = i.castAdd n ↔ j = i := by simp
  simp only [join_apply,OneOne.e,Pi.single_apply,hx,ite_eq_right h,ofReal_zero,zero_mul,add_zero]
  split <;> simp

theorem imag_basis (i : Fin n) :
    join n (Pi.single (Fin.natAdd n i) 1) = I • OneOne.e i := by
  funext j
  have h : j.castAdd n ≠ Fin.natAdd n i := by
    intro e
    have he : j.val = n + i.val := congrArg Fin.val e
    omega
  have hx : Fin.natAdd n j = Fin.natAdd n i ↔ j = i := by simp
  simp only [join_apply,OneOne.e,Pi.single_apply,hx,ite_eq_right h,ofReal_zero,zero_add,Pi.smul_apply,smul_eq_mul]
  split <;> simp

end ANNS.ChapterIII.Pluriharmonic.Metrics
