module

public import ANNS.ChapterIII.FrameNaturality

/-! # ANNS III.2.96. The real basis interleaves x and y, and its cotangent letters are exactly dx and dy -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1350000

namespace ANNS.ChapterIII.Bidegree.Frame

open Complex ExteriorAlgebra ComplexTangent Matrix Positivity OneOne
open ComplexGeometry.Atlas.Paired
open scoped ComplexConjugate Classical ComplexOrder Matrix

variable {n m d p q k : ℕ}

def realLetter (i : Fin p) : Letters p :=
  (1/2:ℂ) • (letter .hol (e i) + letter .anti (e i))

def imagLetter (i : Fin p) : Letters p :=
  (-I/2) • (letter .hol (e i) - letter .anti (e i))

theorem realLetter_eq (i : Fin p) : ι ℂ (realLetter i) = dx i := by
  rw [realLetter,map_smul,map_add]; rfl

theorem imagLetter_eq (i : Fin p) : ι ℂ (imagLetter i) = dy i := by
  rw [imagLetter,map_smul,map_sub]; rfl

def letters (p : ℕ) (k : Fin (p * 2)) : Letters p :=
  ![realLetter (finProdFinEquiv.symm k).1,imagLetter (finProdFinEquiv.symm k).1]
    (finProdFinEquiv.symm k).2

def paired (p : ℕ) (k : Fin (p * 2)) : H p :=
  ComplexGeometry.Atlas.Paired.join p (Pi.basisFun ℝ _ k)

theorem paired_left (i : Fin p) : paired p (index i 0) = e i := by
  rw [paired,Pi.basisFun_apply,join_real]
theorem paired_right (i : Fin p) : paired p (index i 1) = I • e i := by
  rw [paired,Pi.basisFun_apply,join_imag]

theorem letters_left (i : Fin p) : letters p (index i 0) = realLetter i := by
  simp [letters,index]

theorem letters_right (i : Fin p) : letters p (index i 1) = imagLetter i := by
  simp [letters,index]

theorem eval_realLetter (i : Fin p) (v : H p) :
    evalOne v (realLetter i) = (1/2:ℂ) * (v i + conj (v i)) := by
  simp [realLetter,hol,anti,e,dotProduct,Pi.single_apply,mul_add]

theorem eval_imagLetter (i : Fin p) (v : H p) :
    evalOne v (imagLetter i) = (-I/2:ℂ) * (v i - conj (v i)) := by
  simp [imagLetter,hol,anti,e,dotProduct,Pi.single_apply]

end ANNS.ChapterIII.Bidegree.Frame
