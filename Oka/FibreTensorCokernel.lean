module

public import Oka.FibreTensorFactor

/-! Removing a cyclic submodule produces a tensor family on the quotient, via the sheaf cokernel. -/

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

variable {D : Action R F q} {u : E → (F ⟶ G)} {I : Ideal R} {a : F ⟶ L}

theorem exact_composite (x : Z) [Epi a] (j : L ⟶ G) :
    Function.Exact (AbPoint.map x (a ≫ j)) (AbPoint.map x (cokernel.π j)) := by
  intro z
  rw [cokernel_exact x j z]
  constructor
  · rintro ⟨s,rfl⟩
    obtain ⟨y,rfl⟩ := (epi_iff a).mp inferInstance x s
    exact ⟨y,AbPoint.comp x a j y⟩
  · rintro ⟨y,rfl⟩
    exact ⟨_,(AbPoint.comp x a j y).symm⟩

open FiniteLayer
variable (W : Submodule R E) (w : (R ⧸ I) ≃ₗ[R] W)

theorem quotient_stalks (t : Stalks D u) [Epi a] (j : L ⟶ G)
    (e : a ≫ j = u (generator W w)) :
    ∃ v : (E ⧸ W) → (F ⟶ cokernel j),
      Stalks D v ∧ ∀ y, ∃ z, v y = u z ≫ cokernel.π j := by
  have s := W.mkQ_surjective
  choose lift h using s
  let v := fun y => u (lift y) ≫ cokernel.π j
  refine ⟨v,?_,fun y => ⟨lift y,rfl⟩⟩
  intro x
  obtain ⟨f,hf⟩ := t x
  let B := D.stalk x
  obtain ⟨g,hg⟩ := FiniteLayer.right
    (fun y : B.A => generator W w ⊗ₜ[R] y) (W.mkQ.rTensor B.A).toAddMonoidHom
    (AbPoint.map x (a ≫ j)) (AbPoint.map x (cokernel.π j))
    (simple_exact W w) (exact_composite x j)
    (LinearMap.rTensor_surjective _ W.mkQ_surjective) (cokernel_surjective x j)
    B.e f (fun y => by rw [e]; exact hf _ _)
  refine ⟨g,fun y z => ?_⟩
  have k := hg ((lift y) ⊗ₜ[R] z)
  change g (W.mkQ.rTensor B.A ((lift y) ⊗ₜ[R] z)) = _ at k
  rw [LinearMap.rTensor_tmul,h,hf] at k
  exact k.trans (AbPoint.comp x (u (lift y)) (cokernel.π j) _).symm
end Oka.Grauert.FibreTensor
