module

public import ANNS.ChapterIII.CurvatureCoframe
public import ANNS.ChapterI.OrderedEigenvalues

/-! # ANNS III.2.109. Unitary diagonalization of the weighted matrix from Exercise I.2 with ANNS transpose convention -/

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

open Positivity

set_option backward.defeqAttrib.useBackward true

open scoped MatrixOrder Matrix.Norms.L2Operator
open OrderedEigenvalues

variable {G R : Mat n}

def normalizer (G : Mat n) : Mat n := (CFC.sqrt Gᵀ)⁻¹

theorem pull_normalizer (hg : G.PosDef) (R : Mat n) :
    pull R (normalizer G) = (relativeMatrix Rᵀ Gᵀ)ᵀ := by
  have he := (ChapterI.positive_sqrt_posDef hg.transpose).isHermitian.inv.eq
  rw [pull,normalizer,he]
  rfl

theorem normalizer_unit (hg : G.PosDef) : pull G (normalizer G) = 1 := by
  rw [pull_normalizer hg,relativeMatrix]
  have hs : CFC.sqrt Gᵀ * CFC.sqrt Gᵀ = Gᵀ := by
    rw [← sq,CFC.sq_sqrt _ hg.transpose.posSemidef.nonneg]
  have hu := (isUnit_iff_isUnit_det _).mp (ChapterI.positive_sqrt_posDef hg.transpose).isUnit
  conv_lhs => arg 1; lhs; rhs; rw [← hs]
  rw [← Matrix.mul_assoc,nonsing_inv_mul _ hu,one_mul,mul_nonsing_inv _ hu,transpose_one]

def descendingFrame (hg : G.PosDef) (hr : R.IsHermitian) : Coframe G R where
  B := normalizer G * (relativeMatrix_isHermitian hr.transpose hg.transpose).eigenvectorUnitary.val
  γ := (relativeMatrix_isHermitian hr.transpose hg.transpose).eigenvalues
  unit := by
    rw [pull_mul,normalizer_unit hg,pull,transpose_one,mul_one]
    exact congrArg Matrix.transpose
      ((relativeMatrix_isHermitian hr.transpose hg.transpose).eigenvectorUnitary.property.1) |>.trans
        transpose_one
  spectrum := by
    have he := (relativeMatrix_isHermitian hr.transpose hg.transpose).conjStarAlgAut_star_eigenvectorUnitary
    rw [Unitary.conjStarAlgAut_star_apply] at he
    change _ᴴ * _ * _ = _ at he
    rw [pull_mul,pull_normalizer hg,pull,transpose_transpose,he,diagonal_transpose]
    rfl

end ANNS.ChapterIII.Bidegree.FiberHodge
