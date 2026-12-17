module

public import ANNS.ChapterIII.LocalConnection

/-! # ANNS III.2.19. Definition in a trivialization and the formula on arbitrary sections. -/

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

abbrev Sections (U : Opens (H n)) (r : ℕ) := Fin r → Scalar U

def sectionColumn (U : Opens (H n)) (r : ℕ) : Sections U r →ₗ[ℂ] Column U r :=
  LinearMap.pi fun i ↦ (scalar U).toLinearMap.comp (LinearMap.proj i)

theorem section_mul (a : Scalar U) (u : Sections U r) :
    sectionColumn U r (a • u) = front (scalar U a) (sectionColumn U r u) :=
  funext fun i ↦ map_mul (scalar U) a (u i)

theorem section_basis (i : Fin r) :
    sectionColumn U r (Pi.single i 1) = Pi.single i 1 := scalarColumn_unit i

structure Operator (U : Opens (H n)) (r : ℕ) where
  D : Sections U r →ₗ[ℂ] Column U r
  one : ∀ u i, OneForm (D u i)
  leibniz : ∀ (a : Scalar U) (u : Sections U r), D (a • u) =
    front (d (direction U) (scalar U a)) (sectionColumn U r u) + front (scalar U a) (D u)

namespace Operator

variable (B : Operator U r)

def matrix : Square U r := Matrix.of fun i j ↦ B.D (Pi.single j 1) i

theorem one_matrix : IsOne B.matrix := fun _ _ ↦ B.one _ _

theorem local_formula (u : Sections U r) :
    B.D u = operate B.matrix (sectionColumn U r u) := by
  have he : ∑ j, (u j) • (Pi.single j 1 : Sections U r) = u := by
    funext j
    simp [Finset.sum_apply,Pi.single_apply]
  have hs := congrArg B.D he.symm
  rw [map_sum] at hs
  refine hs.trans ?_
  funext i
  simp only [Finset.sum_apply,B.leibniz,section_basis,Pi.add_apply,
    front,Finset.sum_add_distrib,operate_apply,exterior_apply]
  congr 1
  · change (∑ j, d (direction U) (scalar U (u j)) * (Pi.single j 1 : Column U r) i) =
      d (direction U) (scalar U (u i))
    simp [Pi.single_apply]
  exact Finset.sum_congr rfl fun j _ ↦ scalar_comm (u j) (B.matrix i j)

end Operator

end Connection

end ANNS.ChapterIII.Bidegree.WithFrame
