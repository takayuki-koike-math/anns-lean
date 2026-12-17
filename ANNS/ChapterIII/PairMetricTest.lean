module

public import ANNS.ChapterIII.PairDifferential

/-! # ANNS III.2.20. It suffices to check compatibility on sections. -/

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

theorem on_basis (Γ : Square U r) (i : Fin r) :
    operate Γ (Pi.single i 1) = Γ.col i := by
  rw [operate_apply,exterior_basis,zero_add,Matrix.mulVec_single_one]

theorem basis_test {M Γ : Square U r} (hM : Typed 0 0 M)
    (h : ∀ i j : Fin r, d (direction U) (pairing M (Pi.single j 1) (Pi.single i 1)) =
      pairing M (operate Γ (Pi.single j 1)) (Pi.single i 1) +
        pairing M (Pi.single j 1) (operate Γ (Pi.single i 1))) : MetricRule M Γ := by
  apply Matrix.ext
  intro i j
  have e := h i j
  rw [pairing_entry,contracted_mul,on_basis,on_basis,pairing,contracted_basis] at e
  rw [Matrix.add_apply,add_comm]
  simp only [Matrix.mul_apply]
  apply e.trans
  exact congrArg (_ + ·) (Finset.sum_congr rfl fun k _ ↦ zero_comm (hM k j) _)

theorem sections_test {M Γ : Square U r} (hM : Typed 0 0 M) (hΓ : IsOne Γ) :
    MetricRule M Γ ↔ ∀ u v : Sections U r,
      let s := sectionColumn U r u
      let t := sectionColumn U r v
      d (direction U) (pairing M s t) =
        pairing M (operate Γ s) t + pairing M s (operate Γ t) := by
  constructor
  · intro h u v
    have he := h.pair hM hΓ (u := sectionColumn U r u)
      (fun i ↦ total_mem (scalar_degree (u i)) (show 0+0=0 from rfl)) (sectionColumn U r v)
    rwa [pow_zero,one_smul] at he
  · intro h
    refine basis_test hM fun i j ↦ ?_
    simpa only [section_basis] using h (Pi.single j 1) (Pi.single i 1)

end Connection

end ANNS.ChapterIII.Bidegree.WithFrame
