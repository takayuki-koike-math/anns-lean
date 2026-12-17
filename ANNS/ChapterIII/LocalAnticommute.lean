module

public import ANNS.ChapterIII.DegreeOneWedge

/-! # ANNS III.2.19. The exterior sign for arbitrary bidegrees. -/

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

open ExteriorAlgebra in
theorem two_words_comm (a : Fin p → H n) (b : Fin q → H n)
    (c : Fin r → H n) (e : Fin s → H n) :
    (word .hol a * word .anti b) * (word .hol c * word .anti e) =
      ((-1:ℂ)^((r+s)*(p+q))) • ((word .hol c * word .anti e) * (word .hol a * word .anti b)) := by
  unfold word
  rw [ιMulti_mul_ιMulti,ιMulti_mul_ιMulti,ιMulti_mul_ιMulti_anticomm,Units.smul_def]
  simp only [Units.val_pow_eq_pow_val,Units.val_neg,Units.val_one,← Int.cast_smul_eq_zsmul ℂ,
    Int.cast_pow,Int.cast_neg,Int.cast_one]

theorem wedge_comm {u v : Local U} (hu : u ∈ degree U p q) (hv : v ∈ degree U r s) :
    u * v = ((-1:ℂ)^((r+s)*(p+q))) • (v*u) := by
  induction hu using Submodule.span_induction with
  | mem _ ha =>
    obtain ⟨a,j,k,rfl⟩ := ha
    induction hv using Submodule.span_induction with
    | mem _ hb =>
      obtain ⟨b,l,m,rfl⟩ := hb
      rw [wedge_simple,wedge_simple,mul_comm a,two_words_comm,tmul_smul]
    | zero => simp
    | add z t _ _ ha hb => rw [mul_add _ z t,add_mul z t,smul_add,ha,hb]
    | smul c _ _ ha => rw [mul_smul_comm,smul_mul_assoc,ha,smul_comm]
  | zero => simp
  | add z t _ _ ha hb => rw [add_mul z t,mul_add _ z t,smul_add,ha,hb]
  | smul c _ _ ha => rw [smul_mul_assoc,mul_smul_comm,ha,smul_comm]

theorem one_move {u v : Local U} (hu : OneForm u) (hv : v ∈ degree U r s) :
    u * v = ((-1:ℂ)^(r+s)) • (v*u) := by
  obtain ⟨a,ha,b,hb,rfl⟩ := hu
  rw [add_mul,mul_add,smul_add,wedge_comm ha hv,wedge_comm hb hv,Nat.zero_add,Nat.add_zero,
    Nat.mul_one]

theorem one_swap {u v : Local U} (hu : OneForm u) (hv : OneForm v) : u * v = -(v*u) := by
  obtain ⟨a,ha,b,hb,rfl⟩ := hv
  rw [mul_add,add_mul,one_move hu ha,one_move hu hb,Nat.zero_add,Nat.add_zero,pow_one,
    minus,minus,neg_add]

end Connection

end ANNS.ChapterIII.Bidegree.WithFrame
