module

public import Oka.FibreTensorTransport

/-! Stalkwise tensor identities imply the balanced laws on the sheaf, and detect epimorphisms. -/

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

variable {D : Action R F q} {u : E → (F ⟶ G)} (t : Stalks D u)

theorem ext (D : Action R F q) {a b : F ⟶ G}
    (h : ∀ x : Z, ∀ z : (D.stalk x).A,
      AbPoint.map x a ((D.stalk x).e z) = AbPoint.map x b ((D.stalk x).e z)) : a = b := by
  apply AbPoint.ext
  intro x z
  obtain ⟨z,rfl⟩ := (D.stalk x).e.surjective z
  exact h x z

include t in
theorem Stalks.zero : u 0 = 0 := by
  apply FibreTensor.ext D
  intro x z
  obtain ⟨e,he⟩ := t x
  rw [AbPoint.zero]
  exact (he 0 z).symm.trans (by rw [TensorProduct.zero_tmul,map_zero])

include t in
theorem Stalks.add (y z : E) : u (y+z) = u y + u z := by
  apply FibreTensor.ext D
  intro x s
  obtain ⟨e,he⟩ := t x
  rw [AbPoint.add]
  exact (he _ s).symm.trans (by rw [TensorProduct.add_tmul,map_add,he,he]; rfl)

include t in
theorem Stalks.smul (r : R) (y : E) : u (r • y) = D.scalar r ≫ u y := by
  apply FibreTensor.ext D
  intro x z
  obtain ⟨e,he⟩ := t x
  rw [AbPoint.comp,D.at_point]
  exact (he _ z).symm.trans (by rw [TensorProduct.smul_tmul]; exact he _ _)

include t in
theorem Stalks.epi {w : E' → (F ⟶ L)} (s : Stalks D w) (l : E →ₗ[R] E')
    (a : G ⟶ L) (i : ∀ y, u y ≫ a = w (l y)) (j : Function.Surjective l) : Epi a :=
  (AbPoint.epi_iff a).mpr (fun x => onto (D.stalk x) (t x) (s x) l a i j)

theorem Reduction.epi {I : Ideal R} {a : F ⟶ G} (r : Reduction D I a) : Epi a :=
  (AbPoint.epi_iff a).mpr (fun x => (r x).1)
end Oka.Grauert.FibreTensor
