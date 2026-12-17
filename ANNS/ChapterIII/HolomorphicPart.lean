module

public import ANNS.ChapterIII.PairMetricTest
public import ANNS.ChapterIII.ChernGauge

/-! # ANNS III.2.20. Recognizing the prescribed anti-holomorphic part on sections. -/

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

theorem holOp_degree {Γ : Square U r} (hΓ : Typed 1 0 Γ) {u : Column U r}
    (hu : TypedColumn p q u) : TypedColumn (p+1) q (holOp Γ u) := by
  have he := hΓ.apply hu
  rw [Nat.add_comm 1,Nat.zero_add] at he
  exact fun i ↦ Submodule.add_mem _ (hol_shift _ (hu i)) (he i)

theorem op_unit (t : Side) : onForms U t 1 = 0 := by
  have e := partial_wedge t (scalar_degree (1 : Scalar U)) 1
  rw [map_one,one_mul,mul_one,one_mul,Nat.zero_add,pow_zero,one_smul] at e
  exact (add_left_cancel ((add_zero _).trans e)).symm

theorem component_basis (t : Side) (i : Fin r) :
    component U r t (Pi.single i 1) = 0 := by
  funext j
  rw [component_apply]
  by_cases hij : j = i
  · subst j; rw [Pi.single_eq_same,op_unit]; rfl
  rw [Pi.single_eq_of_ne hij,map_zero]; rfl

theorem subtract_anti (Γ : Square U r) (v : Column U r) :
    operate Γ v - component U r .anti v = holOp Γ v := by
  rw [operate_decomp,LinearMap.add_apply,add_sub_cancel_right]

theorem prescribed_iff (Γ : Square U r) :
    (∀ u : Sections U r, TypedColumn 1 0
      (operate Γ (sectionColumn U r u) - component U r .anti (sectionColumn U r u))) ↔
      Typed 1 0 Γ := by
  constructor
  · intro e i j
    have h := e (Pi.single j 1)
    rw [section_basis,on_basis,component_basis,sub_zero] at h
    exact h i
  · intro e u
    rw [subtract_anti]
    exact holOp_degree e (p := 0) (q := 0) (fun i ↦ scalar_degree (u i))

end Connection

end ANNS.ChapterIII.Bidegree.WithFrame
