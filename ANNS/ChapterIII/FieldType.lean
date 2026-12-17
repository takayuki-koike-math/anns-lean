module

public import ANNS.ChapterIII.FieldValues
public import ANNS.ChapterIII.TotalForms
public import ANNS.ChapterIII.GeneratorInduction

/-! # ANNS III.1, p.373. Pointwise detection of bidegrees and their preservation -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 680000

namespace ANNS.ChapterIII.Bidegree

open Complex
open scoped ComplexConjugate Classical

open ComplexTangent TopologicalSpace Filter Set
open scoped ContDiff Topology
open scoped TensorProduct

variable {n p q : ℕ}

open TensorProduct OneOne

variable {M N : Type} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]

open Positivity Matrix

def ofType (p q : ℕ) (v : Alg n) : Prop :=
  (1:ℂ) ⊗ₜ[ℂ] v ∈ forms ℂ n p q

theorem sample_type (l : M →ₗ[ℂ] ℂ) {w : Field M n} (h : w ∈ forms M n p q) :
    ofType p q (sample l w) := by
  unfold ofType
  induction h using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a,r,s,rfl⟩ := hx
    rw [sample_pure,← smul_tmul,smul_eq_mul,mul_one]
    exact pure_mem _ _ _
  | zero => simp
  | add _ _ _ _ hx hy => rw [map_add,tmul_add]; exact Submodule.add_mem _ hx hy
  | smul _ _ _ hx => rw [map_smul,tmul_smul]; exact Submodule.smul_mem _ _ hx

theorem sample_typed {X : Type} (l : X → M →ₗ[ℂ] ℂ)
    (hs : ∀ u v : M, (∀ x, l x u = l x v) → u = v) {w : Field M n}
    (h : ∀ x, ofType p q (sample (l x) w)) : w ∈ forms M n p q := by
  rw [← component_expansion w]
  apply Submodule.sum_mem
  intro i _
  obtain ⟨r,s,J,K,rfl⟩ := exterior_decode i
  by_cases ht : (r,s) = (p,q)
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj ht
    rw [← monomial_basis]
    exact pure_mem _ _ _
  · have he : component ((exteriorBasis n).coord (code J K)) w = 0 := by
      apply hs
      intro x
      have hz := LinearMap.mem_ker.mp (outside_degree ht J K (h x))
      rw [readCoeff_apply,smul_eq_mul,mul_one] at hz
      rw [sample_component,map_zero]
      exact hz
    rw [he,zero_tmul]
    exact Submodule.zero_mem _

theorem back_word (J : Matrix (Fin n) (Fin q) ℂ) (s : Side) (r : Fin p → H n) :
    back J (word s r) = word s (fun i ↦ match s with
      | .hol => r i ᵥ* J
      | .anti => conj (conj (r i) ᵥ* J)) := by
  have h (v : H n) : cotangent J (letter .anti v) =
      letter .anti (conj (conj v ᵥ* J)) := by
    simpa only [starRingEnd_self_apply] using cotangent_anti J (conj v)
  cases s <;> simp only [word,back,ExteriorAlgebra.map_apply_ιMulti,Function.comp_def,
    cotangent_hol,h]

theorem back_type {m : ℕ} (J : Matrix (Fin n) (Fin m) ℂ) {v : Alg n} (h : ofType p q v) :
    ofType p q (back J v) := by
  let L : Field ℂ n →ₗ[ℂ] Field ℂ m := TensorProduct.map LinearMap.id (back J).toLinearMap
  have ht : forms ℂ n p q ≤ Submodule.comap L (forms ℂ m p q) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨a,r,s,rfl⟩
    rw [SetLike.mem_coe,Submodule.mem_comap]
    change a ⊗ₜ[ℂ] back J (word .hol r * word .anti s) ∈ _
    rw [map_mul,back_word,back_word]
    exact pure_mem _ _ _
  exact ht h

end ANNS.ChapterIII.Bidegree
