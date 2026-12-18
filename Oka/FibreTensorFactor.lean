module

public import Oka.FibreTensorLaws

/-! Descent through a coefficient quotient and recognition of a simple layer as a subsheaf. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.FibreTensor
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Cartan AbPoint
variable {Z : Type} [TopologicalSpace Z] {F G L : AbSheaf Z}
variable {R : Type} [CommRing R] {E E' : Type}
variable [AddCommGroup E] [Module R E] [AddCommGroup E'] [Module R E']
variable {q : ℕ} {P : AbSheaf Z ⥤ AddCommGrpCat.{0}}
open scoped TensorProduct
variable {A : Type} [AddCommGroup A] [Module R A]

variable {D : Action R F q} {u : E → (F ⟶ G)} {I : Ideal R} {a : F ⟶ L}

theorem killed (y : E) (hy : ∀ r ∈ I, r • y = 0)
    (z : A) (hz : z ∈ I • (⊤ : Submodule R A)) :
    y ⊗ₜ[R] z = 0 := by
  refine Submodule.smul_induction_on hz ?_ ?_
  · intro r hr v _
    rw [← TensorProduct.smul_tmul,hy r hr,TensorProduct.zero_tmul]
  · intro v w hv hw
    rw [TensorProduct.tmul_add,hv,hw,add_zero]

theorem Stalks.factor (t : Stalks D u) (r : Reduction D I a)
    (y : E) (hy : ∀ s ∈ I, s • y = 0) :
    ∃ j : L ⟶ G, a ≫ j = u y := by
  have := r.epi
  have l (x : Z) (z : V x F) (hz : AbPoint.map x a z = 0) : AbPoint.map x (u y) z = 0 := by
    obtain ⟨z,rfl⟩ := (D.stalk x).e.surjective z
    obtain ⟨e,he⟩ := t x
    exact (he y z).symm.trans (by rw [killed y hy z (((r x).2 z).mp hz),map_zero])
  exact ⟨_,AbPoint.desc_comm a (u y) l⟩

open FiniteLayer
variable (W : Submodule R E) (w : (R ⧸ I) ≃ₗ[R] W)

theorem simple_killed (s : R) (hs : s ∈ I) : s • generator W w = 0 := by
  have e : s • (1 : R ⧸ I) = 0 := by
    change Ideal.Quotient.mk I s * 1 = 0
    rw [mul_one,Ideal.Quotient.eq_zero_iff_mem]
    exact hs
  rw [generator,← map_smul,← map_smul,e,map_zero,map_zero]

theorem simple_subsheaf (t : Stalks D u) (r : Reduction D I a) (h : Flat D) :
    ∃ j : L ⟶ G, a ≫ j = u (generator W w) ∧ Mono j := by
  have := r.epi
  obtain ⟨j,hj⟩ := t.factor r _ (simple_killed W w)
  refine ⟨j,hj,mono_of_kernel a _ j hj ?_⟩
  intro x z hz
  obtain ⟨z,rfl⟩ := (D.stalk x).e.surjective z
  obtain ⟨e,he⟩ := t x
  have := h x
  exact ((r x).2 z).mpr ((simple_ker W w z).mp
    ((map_eq_zero_iff e e.injective).mp ((he _ z).trans hz)))
end Oka.Grauert.FibreTensor
