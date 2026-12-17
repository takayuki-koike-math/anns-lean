module

public import ANNS.ChapterIII.TestFormPull
public import ANNS.ChapterIII.DensityInvariance
public import ANNS.ChapterIII.ComplementPairing

/-! # ANNS III.1, p.373. Pairing distribution-valued forms with test forms in complementary degrees -/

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

open MeasureTheory Positivity

def topTest (v : Alg n) : Field (Test U) n →ₗ[ℂ] Test U :=
  component ((density n).comp (LinearMap.mulLeft ℂ v))

theorem topTest_pure (v : Alg n) (φ : Test U) (a : Alg n) :
    topTest v (φ ⊗ₜ[ℂ] a) = density n (v*a) • φ := component_pure _ _ _

theorem topTest_apply (v : Alg n) (η : Field (Test U) n) (hx : x ∈ U) :
    topTest v η x = density n (v * evaluate U x (includeForm U η)) := by
  rw [show evaluate U x (includeForm U η) = _ from includeForm_apply η ⟨x,hx⟩]
  exact sample_component ((testTable U).eval ⟨x,hx⟩)
    ((density n).comp (LinearMap.mulLeft ℂ v)) η

def actOne (U : Opens (H n)) :
    Current U →ₗ[ℂ] Alg n →ₗ[ℂ] Field (Test U) n →ₗ[ℂ] ℂ where
  toFun T := {
    toFun := fun v ↦ T.toLinearMap.comp (topTest v)
    map_add' := fun a b ↦ by
      apply LinearMap.ext
      intro η
      have he : topTest (a+b) η = topTest a η + topTest b η := by
        apply test_ext
        intro y hy
        change _ = topTest a η y + topTest b η y
        rw [topTest_apply _ _ hy,topTest_apply _ _ hy,topTest_apply _ _ hy,add_mul,map_add]
      exact (congrArg T he).trans (map_add T _ _)
    map_smul' := fun c a ↦ by
      apply LinearMap.ext
      intro η
      have he : topTest (c • a) η = c • topTest a η := by
        apply test_ext
        intro y hy
        change _ = c • topTest a η y
        rw [topTest_apply _ _ hy,topTest_apply _ _ hy,smul_mul_assoc,map_smul]
      exact (congrArg T he).trans (map_smul T _ _) }
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def action (U : Opens (H n)) :
    Field (Current U) n →ₗ[ℂ] Field (Test U) n →ₗ[ℂ] ℂ := TensorProduct.lift (actOne U)

theorem action_pure (T : Current U) (v : Alg n) (η : Field (Test U) n) :
    action U (T ⊗ₜ[ℂ] v) η = T (topTest v η) := rfl

theorem action_basic (T : Current U) (v : Alg n) (φ : Test U) (a : Alg n) :
    action U (T ⊗ₜ[ℂ] v) (φ ⊗ₜ[ℂ] a) = density n (v*a) * T φ := by
  rw [action_pure,topTest_pure,map_smul,smul_eq_mul]

def distributionTable (U : Opens (H n)) : Table (Test U) (Current U) where
  eval φ := {
    toFun := fun T ↦ T φ
    map_add' := fun _ _ ↦ rfl
    map_smul' := fun _ _ ↦ rfl }
  sep _ _ h := ContinuousLinearMap.ext h

abbrev tested (U : Opens (H n)) := (distributionTable U).values n

theorem tested_pure (T : Current U) (v : Alg n) (φ : Test U) :
    tested U (T ⊗ₜ[ℂ] v) φ = T φ • v := Table.values_pure _ _ _ _

theorem action_tested (T : Field (Current U) n) (φ : Test U) (a : Alg n) :
    action U T (φ ⊗ₜ[ℂ] a) = density n (tested U T φ * a) := by
  induction T using TensorProduct.inductionOn with
  | tmul u v =>
    rw [action_basic,tested_pure,smul_mul_assoc,map_smul,smul_eq_mul,mul_comm]
  | add x y hx hy =>
    rw [map_add,LinearMap.add_apply,hx,hy,map_add,Pi.add_apply,add_mul,map_add]

theorem action_ext {S T : Field (Current U) n}
    (he : ∀ φ : Test U, ∀ a : Alg n, action U S (φ ⊗ₜ[ℂ] a) = action U T (φ ⊗ₜ[ℂ] a)) : S = T := by
  apply (distributionTable U).ext
  intro φ
  apply (exteriorBasis n).ext_elem
  intro j
  have h := he φ (complementary j)
  rw [action_tested,action_tested,read_density,read_density] at h
  exact h

end ANNS.ChapterIII.Bidegree
