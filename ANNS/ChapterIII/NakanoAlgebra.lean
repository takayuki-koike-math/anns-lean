module

public import ANNS.ChapterIII.KahlerDuality

/-! # ANNS III.2.106. The graded Jacobi calculation with both odd brackets expanded -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

namespace ANNS.ChapterIII.Bidegree.FiberHodge

open Complex ComplexTangent ExteriorAlgebra OneOne
open scoped ComplexConjugate Classical ContDiff Topology TensorProduct ComplexOrder Matrix
open WithFrame WithFrame.Connection.Radial Set.powersetCard

variable {n p q k l r m : ℕ} {S T : Idx n} {v w u : Alg n} {i j : Fin (n+n)}

open TopologicalSpace Filter Set
open WithFrame.Connection

variable {U V : Opens (H n)} {x : H n} {a : H n → Mat n}
    {P Q : Mat n → Module.End ℂ (Alg n)}


section
variable {R : Type} [Ring R] [Algebra ℂ R]

omit [Algebra ℂ R] in
theorem graded_jacobi (H D B : R) :
    D * (B * H - H * B) + (B * H - H * B) * D +
      (H * (B * D - D * B) + (B * D - D * B) * H) =
    -((H * D + D * H) * B - B * (H * D + D * H)) := by
  simp only [mul_sub,sub_mul,add_mul,mul_add,mul_assoc]
  abel

theorem nakano_algebra (H D B X Y T : R) (ht : T = H * D + D * H)
    (hh : B * H - H * B = I • X) (hd : B * D - D * B = (-I) • Y) :
    D * X + X * D = H * Y + Y * H + (I • T * B - B * (I • T)) := by
  have he := graded_jacobi H D B
  rw [ht,mul_smul_comm,smul_mul_assoc,← smul_sub]
  rw [hh,hd,mul_smul_comm,smul_mul_assoc,mul_smul_comm,smul_mul_assoc,← smul_add,
    ← smul_add,neg_smul,← sub_eq_add_neg] at he
  apply smul_right_injective _ I_ne_zero
  dsimp only
  rw [smul_add I (H * Y + Y * H),smul_smul,I_mul_I,neg_one_smul,← he]
  abel
end

end ANNS.ChapterIII.Bidegree.FiberHodge
