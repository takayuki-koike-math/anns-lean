module

public import ANNS.ChapterIII.GradedLeibniz

/-! # ANNS III.2.19. Moving a one-form past a homogeneous form. -/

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

def OneForm (u : Local U) : Prop :=
  ∃ a ∈ degree U 1 0, ∃ b ∈ degree U 0 1, u = a+b

theorem hol_one {u : Local U} (hu : u ∈ degree U 1 0) : OneForm u :=
  ⟨u,hu,0,Submodule.zero_mem _,(add_zero _).symm⟩

theorem anti_one {u : Local U} (hu : u ∈ degree U 0 1) : OneForm u :=
  ⟨0,Submodule.zero_mem _,u,hu,(zero_add _).symm⟩

theorem d_one {u : Local U} (hu : u ∈ degree U 0 0) : OneForm (d (direction U) u) :=
  ⟨_,hol_shift _ hu,_,anti_shift _ hu,rfl⟩

theorem minus (v : Local U) : (-1:ℂ) • v = -v := neg_one_smul ℂ v

theorem one_leibniz {u : Local U} (t : Side) (hu : OneForm u) (v : Local U) :
    onForms U t (u*v) = onForms U t u * v - u * onForms U t v := by
  obtain ⟨a,ha,b,hb,rfl⟩ := hu
  rw [add_mul,map_add,partial_wedge t ha,partial_wedge t hb,map_add,add_mul,add_mul]
  simp only [Nat.zero_add,Nat.add_zero,pow_one]
  rw [minus,minus]
  abel

theorem d_one_leibniz {u : Local U} (hu : OneForm u) (v : Local U) :
    d (direction U) (u*v) = d (direction U) u * v - u * d (direction U) v := by
  simp only [d,LinearMap.add_apply,← show onForms U = derivative (direction U) from rfl,
    one_leibniz _ hu,add_mul,mul_add]
  abel

theorem gen_move (a : Scalar U) (t : Side) (i : Fin n)
    {v : Local U} (hv : v ∈ degree U p q) :
    (a ⊗ₜ[ℂ] basisGen t i) * v = ((-1:ℂ)^(p+q)) • (v * (a ⊗ₜ[ℂ] basisGen t i)) := by
  induction hv using Submodule.span_induction with
  | mem _ hu =>
    obtain ⟨b,j,k,rfl⟩ := hu
    rw [wedge_simple,wedge_simple,mul_comm a,gen_sign,tmul_smul]
  | zero => simp
  | add _ _ _ _ hu hv => rw [mul_add,add_mul,smul_add,hu,hv]
  | smul c _ _ hu => rw [mul_smul_comm,hu,smul_mul_assoc,smul_comm]

end Connection

end ANNS.ChapterIII.Bidegree.WithFrame
