module

public import ANNS.ChapterIII.WedgeConjugation

/-! # ANNS III.2.20. Uniqueness of the (1,0) and (0,1) parts in a matrix of one-forms. -/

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

theorem two_parts {a b c e : Local U}
    (ha : a ∈ degree U 1 0) (hb : b ∈ degree U 0 1)
    (hc : c ∈ degree U 1 0) (he : e ∈ degree U 0 1) (h : a + b = c + e) : a = c := by
  have hs : a-c = e-b := sub_eq_sub_iff_add_eq_add.mpr (h.trans (add_comm c e))
  have h₁ := Submodule.sub_mem _ ha hc
  have h₂ : a-c ∈ degree U 0 1 := hs.symm ▸ Submodule.sub_mem _ he hb
  apply sub_eq_zero.mp
  rw [← formula_93 h₁]
  refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
  have t : readCoeff i j (a-c) = 0 := LinearMap.mem_ker.mp
    ((outside_degree (u := 0) (v := 1) (by decide) i j) h₂)
  rw [t,zero_tmul]

theorem matrix_parts {A B C D : Table U r s} (ha : Typed 1 0 A) (hb : Typed 0 1 B)
    (hc : Typed 1 0 C) (hd : Typed 0 1 D) (e : A+B = C+D) : A = C :=
  Matrix.ext fun i j ↦ two_parts (ha i j) (hb i j) (hc i j) (hd i j)
    (congrArg (fun Z ↦ Z i j) e)

end Connection

end ANNS.ChapterIII.Bidegree.WithFrame
