module

public import ANNS.ChapterIII.DiagonalNakano

/-! # ANNS III.2.109. Unitary diagonal coframes and naturality of the line bundle commutator -/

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

open Matrix

open WithFrame.Connection Positivity

set_option backward.defeqAttrib.useBackward true

set_option maxRecDepth 4096

structure Coframe (G R : Mat n) where
  B : Mat n
  γ : Fin n → ℝ
  unit : pull G B = 1
  spectrum : pull R B = diag γ

variable {G R B : Mat n}

theorem back_lineOperator (hg : G.PosDef) (hb : B.det ≠ 0) (R : Mat n) (v : Alg n) :
    back B (lineOperator G R v) =
      lineOperator (pull G B) (pull R B) (back B v) := by
  rw [lineOperator_apply,lineOperator_apply,map_sub,map_mul,back_oneOne,
    ← lower_pull hg hb,← lower_pull hg hb,map_mul,back_oneOne]

namespace Coframe
variable (d : Coframe G R)

theorem invertible : IsUnit d.B := isUnit_of_pull_one d.unit

theorem nonsingular : d.B.det ≠ 0 :=
  isUnit_iff_ne_zero.mp ((isUnit_iff_isUnit_det _).mp d.invertible)

theorem normalized (v : Alg n) :
    back d.B (lineOperator G R v) = lineOperator 1 (diag d.γ) (back d.B v) := by
  rw [lineOperator_apply,lineOperator_apply,map_sub,map_mul,back_oneOne,
    d.spectrum,normal_lower d.unit,normal_lower d.unit,map_mul,back_oneOne,d.spectrum,
    lower_one,lower_one]

theorem monomial (J : Index p n) (K : Index q n) (a : ℂ)
    (hv : back d.B v = a • Bidegree.monomial J K) :
    lineOperator G R v =
      ((selected d.γ J + selected d.γ K - ∑ i,d.γ i : ℝ) : ℂ) • v := by
  apply back_injective d.invertible
  rw [d.normalized,map_smul,hv,map_smul,diagonal_monomial,smul_comm]

theorem entry (i : Fin n) :
    OneOne.h R (d.B *ᵥ e i) (d.B *ᵥ e i) = (d.γ i : ℂ) := by
  rw [← h_pull,d.spectrum,h_e,diag,diagonal_apply_eq]

theorem column_ne (i : Fin n) : d.B *ᵥ e i ≠ 0 := by
  intro he
  have hh := h_pull G d.B (e i) (e i)
  rw [d.unit,h_e,one_apply_eq,he,h_matrix,zero_dotProduct] at hh
  exact one_ne_zero hh

theorem positive (hr : R.PosDef) (i : Fin n) : 0 < d.γ i := by
  have hp := h_positive hr _ (d.column_ne i)
  rw [d.entry] at hp
  exact (Complex.pos_iff.mp hp).1

end Coframe

end ANNS.ChapterIII.Bidegree.FiberHodge
