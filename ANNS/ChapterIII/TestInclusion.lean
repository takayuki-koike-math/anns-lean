module

public import ANNS.ChapterIII.PullDolbeault
public import ANNS.ChapterIII.CurrentWeights

/-! # ANNS III.1, (125). Embedding compactly supported test forms in the smooth complex -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 930000

set_option synthInstance.maxHeartbeats 160000

namespace ANNS.ChapterIII.Bidegree

open Complex
open scoped ComplexConjugate Classical

open ComplexTangent TopologicalSpace Filter Set
open scoped ContDiff Topology
open scoped TensorProduct

variable {n p q : ℕ}

open TensorProduct OneOne

open Jacobian Wirtinger Levi

variable {m : ℕ} {U : Opens (H n)} {V : Opens (H m)} {x : H n} {F : H n → H m} {G : H m → H n}

open MeasureTheory

theorem test_ext {φ ψ : Test U} (h : ∀ x ∈ U, φ x = ψ x) : φ = ψ := by
  apply TestFunction.ext
  intro y
  by_cases hy : y ∈ U
  · exact h y hy
  · exact (φ.zero_on_compl hy).trans (ψ.zero_on_compl hy).symm

def testTable (U : Opens (H n)) : Table (↥U) (Test U) where
  eval y := {
    toFun := fun φ ↦ φ y
    map_add' := fun _ _ ↦ rfl
    map_smul' := fun _ _ ↦ rfl }
  sep _ _ he := test_ext fun y hy ↦ he ⟨y,hy⟩

def includeTest (U : Opens (H n)) : Test U →ₗ[ℂ] Scalar U where
  toFun φ := ⟨φ,φ.contDiff.contDiffOn,fun _ hy ↦ φ.zero_on_compl hy⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def includeForm (U : Opens (H n)) : Field (Test U) n →ₗ[ℂ] Field (Scalar U) n :=
  TensorProduct.map (includeTest U) LinearMap.id

theorem includeForm_pure (φ : Test U) (v : Alg n) :
    includeForm U (φ ⊗ₜ[ℂ] v) = includeTest U φ ⊗ₜ[ℂ] v := rfl

theorem includeForm_apply (w : Field (Test U) n) (y : U) :
    evaluate U y (includeForm U w) = (testTable U).values n w y :=
  sample_map (evalScalar U y) (includeTest U) w

theorem includeForm_injective (U : Opens (H n)) : Function.Injective (includeForm U) := by
  intro v w hv
  apply (testTable U).ext
  intro y
  rw [← includeForm_apply,← includeForm_apply,hv]

theorem includeForm_type (w : Field (Test U) n) :
    includeForm U w ∈ forms (Scalar U) n p q ↔ w ∈ forms (Test U) n p q := by
  rw [(scalarTable U).type_iff,(testTable U).type_iff]
  exact forall_congr' fun y ↦ by
    change ofType p q (evaluate U y (includeForm U w)) ↔ _
    rw [includeForm_apply]

theorem includeTest_direction (u : H n) (φ : Test U) :
    includeTest U (TestOp U u φ) = direction U u (includeTest U φ) := by
  apply scalar_ext
  intro y hy
  rw [(direction_eq _ _ hy).eq_of_nhds]
  exact congrFun (testDirection_eq φ u) y

theorem includeForm_derivative (s : Side) (w : Field (Test U) n) :
    includeForm U (onTests U s w) = onForms U s (includeForm U w) := by
  induction w using TensorProduct.inductionOn with
  | tmul φ v =>
    simp only [onTests,onForms,derivative,derive_simple,map_sum,includeForm_pure,partialOp_apply,
      map_smul,map_add,includeTest_direction]
  | add v w hv hw => simp only [map_add,hv,hw]

end ANNS.ChapterIII.Bidegree
