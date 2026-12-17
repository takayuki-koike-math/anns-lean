module

public import ANNS.ChapterIII.PositivePushforward

/-! # ANNS III.1.5 and p.373. Smooth variable test rows as actual compactly supported forms -/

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

variable {U V : Opens (H n)} {x : H n} {F G : H n → H n}

open Matrix Positivity

open Transport

variable {A : H n → Matrix (Fin q) (Fin n) ℂ}

theorem SmoothRows.test_smooth (hA : SmoothRows U A) (d : Alg n →ₗ[ℂ] ℂ) :
    ContDiffOn ℝ ∞ (fun y ↦ d (test (A y))) U := by
  have he (y : H n) : test (A y) = back (A y) (volume q) := by
    rw [volume_one,back_test,Matrix.one_mul]
  simp only [he]
  refine Substitution.smooth_block_weight (J := A) ?_ (volume q) d
  intro s i j
  cases s with
  | hol => exact hA i j
  | anti => exact Complex.conjCLE.toContinuousLinearMap.contDiff.comp_contDiffOn (hA i j)

theorem rowTest_exists (hA : SmoothRows U A) (φ : Test U) :
    ∃ η : Field (Test U) n, ∀ x ∈ U, evaluate U x (includeForm U η) = φ x • test (A x) := by
  have hc (d : Alg n →ₗ[ℂ] ℂ) :
      ∃ a : Test U, ∀ y : U, (testTable U).eval y a = d (φ y • test (A y)) := by
    refine ⟨weighted _ (hA.test_smooth d) φ, fun y ↦ ?_⟩
    rw [map_smul,smul_eq_mul,mul_comm]
    rfl
  obtain ⟨η,hη⟩ := (testTable U).vector (fun y ↦ φ y • test (A y)) hc
  exact ⟨η,fun y hy ↦ (includeForm_apply η ⟨y,hy⟩).trans (hη ⟨y,hy⟩)⟩

def rowTest (hA : SmoothRows U A) (φ : Test U) : Field (Test U) n :=
  (rowTest_exists hA φ).choose

theorem rowTest_apply (hA : SmoothRows U A) (φ : Test U) (hx : x ∈ U) :
    evaluate U x (includeForm U (rowTest hA φ)) = φ x • test (A x) :=
  (rowTest_exists hA φ).choose_spec x hx

theorem rowTest_type (hA : SmoothRows U A) (φ : Test U) :
    rowTest hA φ ∈ forms (Test U) n q q := by
  rw [← includeForm_type]
  apply type_of_evaluate
  intro y hy
  rw [rowTest_apply hA φ hy]
  unfold ofType test pair
  rw [tmul_smul,tmul_smul]
  exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (pure_mem _ _ _))

def pulledRows (F : H n → H n) (A : H n → Matrix (Fin q) (Fin n) ℂ) (x : H n) :=
  A (F x) * hol F x

theorem SmoothRows.pulled (hA : SmoothRows V A) (h : Biholomorphic F G U V) :
    SmoothRows U (pulledRows F A) := by
  intro i j
  simp only [pulledRows,Matrix.mul_apply]
  apply ContDiffOn.sum
  intro k _
  exact ((hA i k).comp (from_chart h).smooth h.map).mul
    ((from_chart h).block_smooth .hol k j)

theorem rowTest_pull (h : Biholomorphic F G U V) (hA : SmoothRows V A) (φ : Test V) :
    pullTest h (rowTest hA φ) = rowTest (hA.pulled h) (scalarTestBack h φ) := by
  apply includeForm_injective
  apply evaluate_ext
  intro y hy
  rw [pullTest_apply _ _ hy,rowTest_apply _ _ (h.map hy),map_smul,back_test,
    rowTest_apply _ _ hy,scalarTestBack_apply _ _ hy]
  rfl

end ANNS.ChapterIII.Bidegree
