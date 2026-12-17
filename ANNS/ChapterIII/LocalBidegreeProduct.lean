module

public import ANNS.ChapterIII.LocalWedgeRing

/-! # ANNS III.2.19. Bidegrees under wedge product, including degrees beyond the dimension. -/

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

abbrev degree (U : Opens (H n)) (p q : ℕ) := forms (Scalar U) n p q

theorem scalar_degree (a : Scalar U) : scalar U a ∈ degree U 0 0 := by
  simpa only [scalar_eq,word_zero,one_mul] using
    pure_mem a (0 : Fin 0 → H n) (0 : Fin 0 → H n)

theorem wedge_degree {u v : Local U} (hu : u ∈ degree U p q) (hv : v ∈ degree U r s) :
    u * v ∈ degree U (p+r) (q+s) := by
  induction hu using Submodule.span_induction with
  | mem _ ha =>
    obtain ⟨a,j,k,rfl⟩ := ha
    induction hv using Submodule.span_induction with
    | mem _ hb =>
      obtain ⟨b,l,m,rfl⟩ := hb
      rw [wedge_simple,mul_assoc,← mul_assoc (word .anti k),word_comm .anti .hol,
        smul_mul_assoc,mul_smul_comm,mul_assoc (word .hol l),← mul_assoc,
        ← word_append,← word_append,tmul_smul]
      exact Submodule.smul_mem _ _ (pure_mem _ _ _)
    | zero => rw [mul_zero]; exact Submodule.zero_mem _
    | add _ _ _ _ ha hb => rw [mul_add]; exact Submodule.add_mem _ ha hb
    | smul _ _ _ ha => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ ha
  | zero => rw [zero_mul]; exact Submodule.zero_mem _
  | add _ _ _ _ ha hb => rw [add_mul]; exact Submodule.add_mem _ ha hb
  | smul _ _ _ ha => rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ ha

theorem gen_sign (j : Fin p → H n) (k : Fin q → H n) (t : Side) (i : Fin n) :
    basisGen t i * (word .hol j * word .anti k) =
      ((-1:ℂ)^(p+q)) • ((word .hol j * word .anti k) * basisGen t i) := by
  rw [basisGen,← mul_assoc,gen_word_comm,smul_mul_assoc,mul_assoc,
    gen_word_comm,mul_smul_comm,smul_smul,pow_add,mul_assoc]

end Connection

end ANNS.ChapterIII.Bidegree.WithFrame
