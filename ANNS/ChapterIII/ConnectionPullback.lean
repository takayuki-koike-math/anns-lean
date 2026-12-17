module

public import ANNS.ChapterIII.LocalConnection

/-! # ANNS III.2.19. Pulling matrices and columns through a holomorphic change of chart. -/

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

variable (h : Substitution F U V)

def pullM (r : ℕ) : Square V r →+* Square U r := (pull h).toRingHom.mapMatrix

def pullC (r : ℕ) : Column V r →ₗ[ℂ] Column U r :=
  LinearMap.pi fun i ↦ h.pullForm.comp (LinearMap.proj i)

theorem pullM_apply (M : Square V r) (i j : Fin r) :
    pullM h r M i j = pull h (M i j) := rfl

theorem pullC_apply (v : Column V r) (i : Fin r) :
    pullC h r v i = pull h (v i) := rfl

theorem pull_scalar (a : Scalar V) : pull h (scalar V a) = scalar U (h.scalarMap a) := by
  apply evaluate_ext
  intro x hx
  change evaluate _ _ (h.pullForm _) = _
  rw [h.pullForm_apply _ hx,scalar_eval,scalar_eval,h.scalarMap_apply a hx,map_smul,map_one]

theorem pullM_degree {M : Square V r} (hM : Typed p q M) :
    Typed p q (pullM h r M) := fun i j ↦ h.pullForm_type (hM i j)

theorem pull_op (t : Side) (M : Square V r) :
    opMatrix t (pullM h r M) = pullM h r (opMatrix t M) :=
  Matrix.ext fun i j ↦ (h.formula_125 t (M i j)).symm

theorem pull_diff (M : Square V r) :
    diff (pullM h r M) = pullM h r (diff M) :=
  Matrix.ext fun i j ↦ (h.pullForm_d (M i j)).symm

theorem pull_exterior (u : Column V r) :
    exterior U r (pullC h r u) = pullC h r (exterior V r u) :=
  funext fun i ↦ (h.pullForm_d (u i)).symm

theorem pull_mulVec (M : Square V r) (u : Column V r) :
    pullC h r (M *ᵥ u) = pullM h r M *ᵥ pullC h r u := by
  funext i
  simp only [mulVec,dotProduct,pullC_apply,pullM_apply,map_sum,map_mul]

theorem pull_single (i : Fin r) :
    pullC h r (Pi.single i 1) = Pi.single i 1 := by
  funext j
  by_cases h : j = i
  · subst j; simp [pullC_apply]
  simp [pullC_apply,Pi.single_eq_of_ne h]

end Connection

end ANNS.ChapterIII.Bidegree.WithFrame
