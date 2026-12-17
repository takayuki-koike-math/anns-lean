module

public import ANNS.ChapterIII.ExteriorCoefficients
public import ANNS.ChapterIII.Dolbeault

/-! # ANNS III.1, p.373. Separating evaluations on arbitrary exterior fields -/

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

def sample (a : M →ₗ[ℂ] ℂ) : Field M n →ₗ[ℂ] Alg n :=
  (TensorProduct.lid ℂ (Alg n)).toLinearMap.comp (TensorProduct.map a LinearMap.id)

def component (d : Alg n →ₗ[ℂ] ℂ) : Field M n →ₗ[ℂ] M :=
  (TensorProduct.rid ℂ M).toLinearMap.comp (TensorProduct.map LinearMap.id d)

theorem sample_pure (a : M →ₗ[ℂ] ℂ) (u : M) (v : Alg n) :
    sample a (u ⊗ₜ[ℂ] v) = a u • v := by
  rw [sample,LinearMap.comp_apply,map_tmul]
  exact TensorProduct.lid_tmul _ _

theorem component_pure (d : Alg n →ₗ[ℂ] ℂ) (u : M) (v : Alg n) :
    component d (u ⊗ₜ[ℂ] v) = d v • u := by
  rw [component,LinearMap.comp_apply,map_tmul]
  exact TensorProduct.rid_tmul _ _

theorem sample_component (a : M →ₗ[ℂ] ℂ) (d : Alg n →ₗ[ℂ] ℂ) (w : Field M n) :
    a (component d w) = d (sample a w) := by
  induction w using TensorProduct.inductionOn with
  | tmul u v => simp only [sample_pure,component_pure,map_smul,smul_eq_mul,mul_comm]
  | add x y hx hy => simp only [map_add,hx,hy]

abbrev Idx (n : ℕ) := Finset (Fin (n+n))

theorem component_expansion (w : Field M n) :
    (∑ j : Idx n, component ((exteriorBasis n).coord j) w ⊗ₜ[ℂ] (exteriorBasis n) j) = w := by
  induction w using TensorProduct.inductionOn with
  | tmul u v =>
    simp only [component_pure,smul_tmul,← tmul_sum]
    rw [show ∑ j : Idx n, (exteriorBasis n).coord j v • (exteriorBasis n) j = v from
      (exteriorBasis n).sum_repr v]
  | add x y hx hy => simp only [map_add,add_tmul,Finset.sum_add_distrib,hx,hy]

theorem component_ext {v w : Field M n}
    (h : ∀ d : Alg n →ₗ[ℂ] ℂ, component d v = component d w) : v = w := by
  rw [← component_expansion v,← component_expansion w]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [h]

theorem sample_ext {X : Type} (a : X → M →ₗ[ℂ] ℂ)
    (hs : ∀ u v : M, (∀ x, a x u = a x v) → u = v) {v w : Field M n}
    (h : ∀ x, sample (a x) v = sample (a x) w) : v = w := by
  apply component_ext
  intro d
  exact hs _ _ fun x ↦ by rw [sample_component,sample_component,h]

theorem sample_map (a : N →ₗ[ℂ] ℂ) (L : M →ₗ[ℂ] N) (w : Field M n) :
    sample a (TensorProduct.map L LinearMap.id w) = sample (a.comp L) w := by
  induction w using TensorProduct.inductionOn with
  | tmul u v => simp only [map_tmul,sample_pure,LinearMap.id_apply,LinearMap.comp_apply]
  | add x y hx hy => simp only [map_add,hx,hy]

end ANNS.ChapterIII.Bidegree
