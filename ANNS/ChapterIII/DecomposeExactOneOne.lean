module

public import ANNS.ChapterIII.ConjugateTransport
public import ANNS.ChapterIII.TotalForms
public import ANNS.ChapterIII.DifferentialC

/-! # ANNS III.2.118. Recovering all three bidegree equations from total exactness -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 210000

namespace ANNS.ChapterIII.LocalDolbeault

open MeasureTheory Metric TopologicalSpace Function Filter Set ComplexTangent Bidegree
open scoped Topology ContDiff Convolution ComplexConjugate Classical TensorProduct
open OneOne Wirtinger

variable {n p q : ℕ} {Ω U V : Opens (H n)}
    {x y z : H n} {f g : H n → ℂ} {i j : Fin n}

variable {M : Type} [AddCommGroup M] [Module ℂ M]

theorem different_degrees {p' q' : ℕ} {u v : Field M n}
    (hu : u ∈ forms M n p q) (hv : v ∈ forms M n p' q')
    (hne : (p,q) ≠ (p',q')) (eq : u = v) : u = 0 := by
  rw [← formula_93 hu]
  refine Finset.sum_eq_zero fun J _ ↦ Finset.sum_eq_zero fun K _ ↦ ?_
  rw [eq,LinearMap.mem_ker.mp (outside_degree hne J K hv),TensorProduct.zero_tmul]

theorem separate_three {u v w z : Field M n}
    (hu : u ∈ forms M n 2 0) (hv : v ∈ forms M n 1 1)
    (hw : w ∈ forms M n 0 2) (hz : z ∈ forms M n 1 1)
    (eq : z = u + v + w) : u = 0 ∧ w = 0 ∧ z = v := by
  have h : u = 0 := by
    rw [← formula_93 hu]
    refine Finset.sum_eq_zero fun J _ ↦ Finset.sum_eq_zero fun K _ ↦ ?_
    have e := congrArg (readCoeff J K) eq
    rw [map_add,map_add,LinearMap.mem_ker.mp (outside_degree (by decide) J K hz),
      LinearMap.mem_ker.mp (outside_degree (by decide) J K hv),
      LinearMap.mem_ker.mp (outside_degree (by decide) J K hw),add_zero,add_zero] at e
    rw [← e,TensorProduct.zero_tmul]
  rw [h,zero_add,add_comm,← sub_eq_iff_eq_add] at eq
  have k := different_degrees hw (Submodule.sub_mem _ hz hv) (by decide) eq.symm
  exact ⟨h,k,sub_eq_zero.mp (eq.trans k)⟩

variable (R : H n → Module.End ℂ M) {u v w : Field M n}

theorem split_exact (hu : u ∈ forms M n 1 0) (hv : v ∈ forms M n 0 1)
    (hw : w ∈ forms M n 1 1) :
    w = Bidegree.d R (u + v) ↔
    derivative R .hol u = 0 ∧ derivative R .anti v = 0 ∧
      w = derivative R .anti u + derivative R .hol v := by
  rw [Bidegree.d,LinearMap.add_apply,map_add,map_add]
  constructor
  · intro e
    apply separate_three (hol_shift (partialOp R .hol) hu)
      (Submodule.add_mem _ (anti_shift (partialOp R .anti) hu) (hol_shift (partialOp R .hol) hv))
      (anti_shift (partialOp R .anti) hv) hw
    rw [e]
    unfold derivative
    abel
  rintro ⟨h,k,e⟩
  rw [h,k,zero_add,add_zero,add_comm,e]

theorem split_closed (h : u ∈ forms M n p q) (e : Bidegree.d R u = 0) :
    derivative R .hol u = 0 ∧ derivative R .anti u = 0 := by
  have eq : derivative R .hol u = - derivative R .anti u :=
    eq_neg_of_add_eq_zero_left e
  have he := different_degrees (hol_shift (partialOp R .hol) h)
    (Submodule.neg_mem _ (anti_shift (partialOp R .anti) h))
    (fun h ↦ Nat.succ_ne_self p (congrArg Prod.fst h)) eq
  refine ⟨he,?_⟩
  exact neg_eq_zero.mp (eq.symm.trans he)

end ANNS.ChapterIII.LocalDolbeault
