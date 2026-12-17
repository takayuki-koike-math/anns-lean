module

public import ANNS.ChapterIII.ExteriorSquare

/-! # ANNS III.1.10. The two degree shifts on coefficient modules -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 395000

namespace ANNS.ChapterIII.Bidegree

open Complex
open scoped ComplexConjugate Classical

open ExteriorAlgebra ComplexTangent
open scoped TensorProduct

variable {n p q : ℕ}

open TensorProduct
variable {M : Type} [AddCommGroup M] [Module ℂ M]

def forms (M : Type) [AddCommGroup M] [Module ℂ M] (n p q : ℕ) :
    Submodule ℂ (Field M n) :=
  Submodule.span ℂ {z | ∃ (a : M) (r : Fin p → H n) (s : Fin q → H n),
    z = a ⊗ₜ[ℂ] (word .hol r * word .anti s)}

theorem pure_mem (a : M) (r : Fin p → H n) (s : Fin q → H n) :
    a ⊗ₜ[ℂ] (word .hol r * word .anti s) ∈ forms M n p q :=
  Submodule.subset_span ⟨a,r,s,rfl⟩

theorem hol_shift (D : Fin n → Module.End ℂ M) {z : Field M n} (hz : z ∈ forms M n p q) :
    derive .hol D z ∈ forms M n (p+1) q := by
  refine (show forms M n p q ≤ Submodule.comap (derive .hol D) (forms M n (p+1) q) from ?_) hz
  apply Submodule.span_le.mpr
  rintro _ ⟨a,r,s,rfl⟩
  rw [SetLike.mem_coe,Submodule.mem_comap,derive_simple]
  apply Submodule.sum_mem
  intro i _
  rw [← mul_assoc,basisGen,← word_succ]
  exact pure_mem _ _ _

theorem anti_shift (D : Fin n → Module.End ℂ M) {z : Field M n} (hz : z ∈ forms M n p q) :
    derive .anti D z ∈ forms M n p (q+1) := by
  refine (show forms M n p q ≤ Submodule.comap (derive .anti D) (forms M n p (q+1)) from ?_) hz
  apply Submodule.span_le.mpr
  rintro _ ⟨a,r,s,rfl⟩
  rw [SetLike.mem_coe,Submodule.mem_comap,derive_simple]
  apply Submodule.sum_mem
  intro i _
  rw [← mul_assoc,basisGen,gen_word_comm,smul_mul_assoc,mul_assoc,← word_succ,tmul_smul]
  exact Submodule.smul_mem _ _ (pure_mem _ _ _)

end ANNS.ChapterIII.Bidegree
