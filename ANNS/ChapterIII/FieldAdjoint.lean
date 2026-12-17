module

public import ANNS.ChapterIII.ChernGauge

/-! # ANNS III.2.20. Evaluation and pullback for matrices of smooth functions. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

namespace ANNS.ChapterIII.Bidegree.WithFrame

open Complex ComplexTangent TopologicalSpace Filter Set
open scoped ComplexConjugate Classical ContDiff Topology TensorProduct
open TensorProduct OneOne Jacobian Wirtinger Levi

variable {n m p q r s : ℕ} {U : Opens (H n)} {V : Opens (H m)} {x : H n} {F : H n → H m}

namespace Connection

open Matrix

variable {k l : ℕ}

def atChange (h : Substitution F U V) (M : Functions V r s) :
    Functions U r s := M.map h.scalarMap

def adjS (M : Functions U r s) : Functions U s r := Mᵀ.map (barScalar U)

theorem adjS_apply (G : Functions U r s) (i : Fin s) (j : Fin r) :
    adjS G i j = barScalar U (G j i) := rfl

theorem eval_adjS (G : Functions U r r) (z : U) :
    evalM z r (adjS G) = (evalM z r G)ᴴ := rfl

theorem adjS_forms (G : Functions U r r) :
    includeM U r (adjS G) = adj (includeM U r G) :=
  Matrix.ext fun i j ↦ (cbar_scalar (G j i)).symm

theorem eval_atChange (h : Substitution F U V) (M : Functions V r r) (z : U) :
    evalM z r (atChange h M) = evalM ⟨F z,h.map z.property⟩ r M :=
  Matrix.ext fun _ _ ↦ h.scalarMap_apply _ z.property

theorem pull_include (h : Substitution F U V) (M : Functions V r r) :
    pullM h r (includeM V r M) = includeM U r (atChange h M) :=
  Matrix.ext fun _ _ ↦ pull_scalar _ _

theorem gram_entry (G M : Matrix (Fin r) (Fin r) ℂ) (i j : Fin r) :
    (Gᴴ * M * G) i j = star (G *ᵥ Pi.single i 1) ⬝ᵥ M *ᵥ (G *ᵥ Pi.single j 1) := by
  rw [Matrix.mulVec_single_one,Matrix.mulVec_single_one,Matrix.mul_assoc,Matrix.mul_apply]
  simp only [Matrix.conjTranspose_apply,Matrix.mul_apply,Matrix.mulVec,dotProduct,Pi.star_apply,
    Matrix.col_apply]

end Connection

end ANNS.ChapterIII.Bidegree.WithFrame
