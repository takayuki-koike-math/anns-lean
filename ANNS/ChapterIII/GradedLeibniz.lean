module

public import ANNS.ChapterIII.LocalBidegreeProduct

/-! # ANNS III.2.19. The actual local derivatives are graded derivations. -/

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

theorem partial_wedge {u : Local U} (t : Side) (hu : u ∈ degree U p q) (v : Local U) :
    onForms U t (u*v) = onForms U t u * v + ((-1:ℂ)^(p+q)) • (u * onForms U t v) := by
  induction hu using Submodule.span_induction with
  | mem _ hu =>
    obtain ⟨a,j,k,rfl⟩ := hu
    induction v using TensorProduct.inductionOn with
    | tmul b v =>
      simp only [wedge_simple,onForms,derivative,derive_simple,Finset.sum_mul,Finset.mul_sum,
        Finset.smul_sum,← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      rw [partial_mul,add_tmul,mul_assoc (basisGen t i),← mul_assoc (basisGen t i),
        gen_sign,smul_mul_assoc,tmul_smul,mul_assoc,mul_assoc,tmul_smul]
    | add _ _ ha hb =>
      simp only [mul_add,map_add,smul_add,ha,hb]
      abel
  | zero => simp
  | add _ _ _ _ ha hb =>
    simp only [add_mul,map_add,smul_add,ha,hb]
    abel
  | smul a _ _ ha =>
    rw [smul_mul_assoc,map_smul,ha,map_smul,smul_add,smul_mul_assoc,smul_mul_assoc,smul_comm]

theorem exterior_wedge {u : Local U} (hu : u ∈ degree U p q) (v : Local U) :
    d (direction U) (u*v) = d (direction U) u * v + ((-1:ℂ)^(p+q)) • (u * d (direction U) v) := by
  change onForms U .hol _ + onForms U .anti _ =
    (onForms U .hol _ + onForms U .anti _) * _ + _ • (_ * (onForms U .hol _ + onForms U .anti _))
  rw [partial_wedge .hol hu,partial_wedge .anti hu,add_mul,mul_add,smul_add]
  abel

theorem exterior_square (v : Local U) : d (direction U) (d (direction U) v) = 0 := by
  change onForms U .hol (onForms U .hol v + onForms U .anti v) +
    onForms U .anti (onForms U .hol v + onForms U .anti v) = _
  rw [map_add,map_add,(mini_exercise_1_10 U .hol).1,(mini_exercise_1_10 U .anti).1,
    zero_add,add_zero,mixed_forms]

end Connection

end ANNS.ChapterIII.Bidegree.WithFrame
