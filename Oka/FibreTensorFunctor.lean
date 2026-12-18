module

public import Oka.FibreTensorInduce

/-! Additivity, identity and composition of the induced arrows. -/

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

variable {D : Action R F q} {u : E → (F ⟶ G)} {w : E' → (F ⟶ L)}
variable [Module.Finite R E] (t : Stalks D u) (s : Stalks D w)

theorem arrow_id : arrow t t LinearMap.id = 𝟙 G := by
  apply t.hom_ext
  intro y
  rw [arrow_comm,Category.comp_id]
  rfl

theorem arrow_add (f g : E →ₗ[R] E') : arrow t s (f+g) = arrow t s f + arrow t s g := by
  apply t.hom_ext
  intro y
  rw [Preadditive.comp_add,arrow_comm,arrow_comm,arrow_comm,LinearMap.add_apply,s.add]

theorem arrow_comp {T : Type} [AddCommGroup T] [Module R T] {H : AbSheaf Z}
    {v : T → (F ⟶ H)} [Module.Finite R E'] (h : Stalks D v)
    (f : E →ₗ[R] E') (g : E' →ₗ[R] T) :
    arrow t s f ≫ arrow s h g = arrow t h (g.comp f) := by
  apply t.hom_ext
  intro y
  rw [← Category.assoc,arrow_comm,arrow_comm,arrow_comm,LinearMap.comp_apply]
end Oka.Grauert.FibreTensor
