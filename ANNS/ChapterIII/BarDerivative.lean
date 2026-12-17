module

public import ANNS.ChapterIII.DifferentialC
public import ANNS.ChapterIII.OmegaPower

/-! # ANNS III.1.11. Conjugation exchanges ∂ and ∂̄, and preserves dᶜ -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 395000

namespace ANNS.ChapterIII.Bidegree

open Complex
open scoped ComplexConjugate Classical

open ComplexTangent TopologicalSpace Filter Set
open scoped ContDiff Topology
open scoped TensorProduct

variable {n p q : ℕ}

open TensorProduct
variable {M : Type} [AddCommGroup M] [Module ℂ M]

def barExterior (n : ℕ) : Alg n →ₗ⋆[ℂ] Alg n where
  toFun := barAlg n
  map_add' := map_add _
  map_smul' := barAlg_smul

def barField (C : M →ₗ⋆[ℂ] M) : Field M n →ₗ⋆[ℂ] Field M n :=
  TensorProduct.map C (barExterior n)

@[simp] theorem barField_basic (C : M →ₗ⋆[ℂ] M) (m : M) (v : Alg n) :
    barField C (m ⊗ₜ[ℂ] v) = C m ⊗ₜ[ℂ] barAlg n v := rfl

def swapSide : Side → Side
  | .hol => .anti
  | .anti => .hol

theorem bar_basis (s : Side) (i : Fin n) :
    barAlg n (basisGen s i) = basisGen (swapSide s) i := by
  change barAlg n (gen s (OneOne.e i)) = gen (swapSide s) (OneOne.e i)
  cases s <;> simp only [gen,barAlg_ι,exchange_hol,exchange_anti,e_conj,swapSide]

theorem barField_derivative {C : M →ₗ⋆[ℂ] M} {R : H n → Module.End ℂ M}
    (hC : ∀ v a, C (R v a) = R v (C a)) (s : Side) (w : Field M n) :
    barField C (derivative R s w) = derivative R (swapSide s) (barField C w) := by
  have hh (i : Fin n) (a : M) :
      C (partialOp R s i a) = partialOp R (swapSide s) i (C a) := by
    cases s <;> simp only [partialOp_apply,map_smulₛₗ,map_add,hC,map_div₀,map_one,
      map_ofNat,swapSide,phaseD,map_neg,conj_I,neg_neg]
  induction w using TensorProduct.inductionOn with
  | tmul a v =>
    simp only [barField_basic,derivative,derive_simple,map_sum,hh,map_mul,bar_basis]
  | add a b ha hb => simp only [map_add,ha,hb]

theorem barField_dc {C : M →ₗ⋆[ℂ] M} {R : H n → Module.End ℂ M}
    (hC : ∀ v a, C (R v a) = R v (C a)) (w : Field M n) :
    barField C (dc R w) = dc R (barField C w) := by
  simp only [dc,LinearMap.smul_apply,LinearMap.sub_apply,map_smulₛₗ,dcScale_bar,map_sub,
    barField_derivative hC,swapSide]
  rw [neg_smul,← smul_neg,neg_sub]

end ANNS.ChapterIII.Bidegree
