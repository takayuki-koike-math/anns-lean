module

public import ANNS.ChapterIII.FormColumns
public import ANNS.ChapterIII.Realize11

/-! # ANNS III.2.17. Increasing multi-indices in (145) and the sign in type (p,0). -/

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

open Positivity

def emptyIndex (n : ℕ) : Index 0 n :=
  OrderEmbedding.ofStrictMono Fin.elim0 (fun i ↦ Fin.elim0 i)

theorem empty_unique (J : Index 0 n) : J = emptyIndex n := RelEmbedding.ext fun i ↦ Fin.elim0 i

theorem word_single (t : Side) (i : Fin n) :
    word t (selector (singleIndex n i)).row = basisGen t i := by
  have he : (selector (singleIndex n i)).row =
      Fin.cons (Pi.single i 1 : H n) (0 : Fin 0 → H n) := by
    funext j
    rw [Subsingleton.elim j 0,selector_row]
    simp [singleIndex]
  rw [he,word_succ,word_zero,mul_one]
  rfl

theorem prepend_anti (J : Index p n) (K : Index 0 n) (i : Fin n) :
    basisGen .anti i * monomial J K =
      ((-1:ℂ)^p) • monomial J (singleIndex n i) := by
  rw [monomial,monomial,word_zero,mul_one,word_single,basisGen,gen_word_comm]

theorem coordinate_formula {v : Local U} (hv : v ∈ forms (Scalar U) n p q) :
    onForms U .anti v =
      ∑ J : Index p n, ∑ K : Index q n, ∑ i : Fin n,
        partialOp (direction U) .anti i (readCoeff J K v) ⊗ₜ[ℂ]
          (basisGen .anti i * monomial J K) := by
  have h := congrArg (onForms U .anti) (formula_93 hv).symm
  simpa only [onForms,derivative,map_sum,derive_simple] using h

theorem coefficient_anti {v : Local U} (hv : v ∈ forms (Scalar U) n p 0)
    (J : Index p n) (i : Fin n) :
    readCoeff J (singleIndex n i) (onForms U .anti v) =
      ((-1:ℂ)^p) • partialOp (direction U) .anti i (readCoeff J (emptyIndex n) v) := by
  apply form_induction (p := p) (q := 0) (fun w ↦ readCoeff J (singleIndex n i) (onForms U .anti w)
    = ((-1:ℂ)^p) • partialOp (direction U) .anti i (readCoeff J (emptyIndex n) w))
    _ _ _ _ hv
  · intro a L K
    rw [empty_unique K]
    simp [onForms,derivative,derive_simple,prepend_anti,tmul_smul,map_sum,ite_and,
      apply_ite (partialOp (direction U) .anti i),smul_ite,Finset.sum_ite_irrel]
  · simp
  · intro a b ha hb
    simp only [map_add,ha,hb,smul_add]
  · intro c a ha
    simp only [map_smul,ha,smul_comm c]

end ANNS.ChapterIII.Bidegree.WithFrame
