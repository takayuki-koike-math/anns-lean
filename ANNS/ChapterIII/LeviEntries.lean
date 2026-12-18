module

public import ANNS.ChapterIII.LeviMonotone

/-! # ANNS III.2.85. Real second derivatives, the complexification convention and the nonnegative rank-one term. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 210000
namespace ANNS.ChapterIII.Plurisubharmonic.Chain

open ANNS.OneVariable Real Metric MeasureTheory Filter Set
open scoped Topology ContDiff Classical

open OneOne Hypersurface Levi Jet ComplexTangent Wirtinger Pluriharmonic
open scoped ComplexOrder ComplexConjugate Matrix

variable {m n : ℕ} {U V : Set (H n)} {W : Set (H m)} {x y v : H n}
  {f g : H n → ℝ} {u w : H n → WithBot ℝ} {s t r ε : ℝ}

open Strict ANNS

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω : Set E} {F : H n → E} {χ : E → ℝ}

def four (a b c d : ℝ) : ℂ :=
  ((a:ℂ) + b + Complex.I * ((c:ℂ)-d)) / 4

theorem four_add (a b c d e f g h : ℝ) :
    four (a+e) (b+f) (c+g) (d+h) = four a b c d + four e f g h := by
  unfold four
  push_cast
  ring

theorem four_mul (t a b c d : ℝ) :
    four (t*a) (t*b) (t*c) (t*d) = t • four a b c d := by
  unfold four
  rw [Complex.real_smul]
  push_cast
  ring

theorem four_product (a b c d : ℝ) :
    four (a*c) (b*d) (a*d) (b*c) =
      (((a:ℂ)-Complex.I*b)/2) * conj (((c:ℂ)-Complex.I*d)/2) := by
  simp only [four,Complex.ofReal_mul,map_div₀,map_sub,map_mul,Complex.conj_ofReal,Complex.conj_I,
    map_ofNat]
  linear_combination (b:ℂ)*d/4 * Complex.I_sq

theorem mixed (hf : ContDiffAt ℝ 2 f x) (v w : H n) :
    form f x v w = four (sndD f x v w) (sndD f x (Complex.I • v) (Complex.I • w))
      (sndD f x v (Complex.I • w)) (sndD f x (Complex.I • v) w) := by
  rw [form,levi_formula (smooth_lift hf)]
  simp only [second_real hf,four]

theorem matrix_entry (f : H n → ℝ) (x : H n) (i j : Fin n) :
    matrix f x i j = form f x (e i) (e j) := rfl

def row (f : H n → ℝ) (x : H n) : H n := fun i ↦ del f x (e i)

def rankOne (f : H n → ℝ) (x : H n) : Mat n :=
  Matrix.vecMulVec (row f x) (star (row f x))

theorem rankOne_entry (f : H n → ℝ) (x : H n) (i j : Fin n) :
    rankOne f x i j = D (lift f) x (e i) * conj (D (lift f) x (e j)) := rfl

theorem rankOne_nonneg (f : H n → ℝ) (x : H n) : (rankOne f x).PosSemidef :=
  Matrix.posSemidef_vecMulVec_self_star _

end ANNS.ChapterIII.Plurisubharmonic.Chain
