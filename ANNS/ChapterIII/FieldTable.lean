module

public import ANNS.ChapterIII.FieldType

/-! # ANNS III.1, p.373. Reconstructing field operators from their values -/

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

variable {m : ℕ} {X : Type} {Y : Type}

structure Table (X M : Type) [AddCommGroup M] [Module ℂ M] where
  eval : X → M →ₗ[ℂ] ℂ
  sep : ∀ u v : M, (∀ x, eval x u = eval x v) → u = v

namespace Table

def values (T : Table X M) (n : ℕ) : Field M n →ₗ[ℂ] X → Alg n :=
  LinearMap.pi fun x ↦ sample (T.eval x)

@[simp] theorem values_pure (T : Table X M) (x : X) (u : M) (v : Alg n) :
    T.values n (u ⊗ₜ[ℂ] v) x = T.eval x u • v := sample_pure _ _ _

theorem ext (T : Table X M) {v w : Field M n}
    (h : ∀ x, T.values n v x = T.values n w x) : v = w :=
  sample_ext _ T.sep h

theorem type_iff (T : Table X M) {v : Field M n} :
    v ∈ forms M n p q ↔ ∀ x, ofType p q (T.values n v x) :=
  ⟨fun h x ↦ sample_type (T.eval x) h,fun h ↦ sample_typed _ T.sep h⟩

theorem realize (T : Table X M) (A : Field N m →ₗ[ℂ] X → Alg n)
    (h : ∀ (a : N) (v : Alg m), ∃ w, ∀ x, T.values n w x = A (a ⊗ₜ[ℂ] v) x) :
    ∃ P : Field N m →ₗ[ℂ] Field M n, ∀ w x, T.values n (P w) x = A w x := by
  have he (w : Field N m) : ∃ v, T.values n v = A w := by
    induction w using TensorProduct.inductionOn with
    | tmul a v =>
      obtain ⟨u,hu⟩ := h a v
      exact ⟨u,funext hu⟩
    | add x y hx hy =>
      obtain ⟨u,hu⟩ := hx
      obtain ⟨v,hv⟩ := hy
      exact ⟨u+v,by rw [map_add,map_add,hu,hv]⟩
  choose L hL using he
  let P : Field N m →ₗ[ℂ] Field M n := {
    toFun := L
    map_add' := fun a b ↦ T.ext fun x ↦ by rw [hL,map_add,map_add,hL,hL]
    map_smul' := fun c a ↦ T.ext fun x ↦ by rw [hL,map_smul,map_smul,hL,RingHom.id_apply] }
  exact ⟨P,fun w x ↦ congrFun (hL w) x⟩

theorem vector (T : Table X M) (f : X → Alg n)
    (h : ∀ d : Alg n →ₗ[ℂ] ℂ, ∃ a, ∀ x, T.eval x a = d (f x)) :
    ∃ w, ∀ x, T.values n w x = f x := by
  choose a ha using h
  refine ⟨∑ i : Idx n, a ((exteriorBasis n).coord i) ⊗ₜ[ℂ] (exteriorBasis n) i,fun x ↦ ?_⟩
  simp only [map_sum,Finset.sum_apply,values_pure,ha]
  exact (exteriorBasis n).sum_repr (f x)

end Table
end ANNS.ChapterIII.Bidegree
