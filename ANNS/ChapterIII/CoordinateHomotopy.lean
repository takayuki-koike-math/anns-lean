module

public import ANNS.ChapterIII.AntiholomorphicProjection

/-! # ANNS III.2.114. An identity on arbitrary exterior tensors for one coordinate primitive -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 210000

namespace ANNS.ChapterIII.LocalDolbeault

open MeasureTheory Metric TopologicalSpace Function Filter Set ComplexTangent Bidegree
open scoped Topology ContDiff Convolution ComplexConjugate Classical TensorProduct
open OneOne Wirtinger

variable {n p q : ℕ} {Ω U V : Opens (H n)}
    {x y z : H n} {f g : H n → ℂ} {i j : Fin n}

open Bidegree.FiberHodge TensorProduct Positivity
variable {M N B : Type} [AddCommGroup M] [Module ℂ M]
    [AddCommGroup N] [Module ℂ N] [AddCommGroup B] [Module ℂ B]

variable (D : Fin n → Module.End ℂ M) (D' : Fin n → Module.End ℂ N)
    (R S : M →ₗ[ℂ] N)

structure Eliminates (i : Fin n) : Prop where
  cancel : ∀ a,D' i (S a) = R a
  commute : ∀ ⦃j⦄,i ≠ j → ∀ a,D' j (S a) = S (D j a)

theorem Eliminates.tensor (he : Eliminates D D' R S i) (a : M) (v : Alg n) :
    derive .anti D' (TensorProduct.map S (ca i) (a ⊗ₜ[ℂ] v)) +
    TensorProduct.map S (ca i) (derive .anti D (a ⊗ₜ[ℂ] v)) +
    TensorProduct.map (R - S.comp (D i)) (omitLetter i) (a ⊗ₜ[ℂ] v) =
    TensorProduct.map R LinearMap.id (a ⊗ₜ[ℂ] v) := by
  simp only [map_tmul,derive_simple,map_sum,← ea_mul,LinearMap.id_apply,
    LinearMap.sub_apply,LinearMap.comp_apply]
  rw [← Finset.sum_add_distrib, Finset.sum_eq_single i]
  · rw [he.cancel,omitLetter,LinearMap.comp_apply,sub_tmul,
      ca_ea,ite_eq_left rfl,tmul_sub,tmul_sub]
    abel
  · intro j _ hji
    rw [he.commute hji.symm,ca_ea,ite_eq_right hji.symm,zero_sub,tmul_neg,add_neg_cancel]
  · simp

theorem Eliminates.identity (he : Eliminates D D' R S i) (u : Field M n) :
    derive .anti D' (TensorProduct.map S (ca i) u) +
    TensorProduct.map S (ca i) (derive .anti D u) +
    TensorProduct.map (R - S.comp (D i)) (omitLetter i) u =
    TensorProduct.map R LinearMap.id u := by
  induction u using TensorProduct.inductionOn with
  | tmul a v => exact he.tensor D D' R S a v
  | add a b ha hb =>
    simp only [map_add,← ha,← hb]
    abel

end ANNS.ChapterIII.LocalDolbeault
