module

public import Oka.FibreTensorPresentation
public import Oka.FibreTensorTransport

/-! Transport along a change of basis. The sheaf map is an isomorphism as soon as the point models are tensors. -/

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

theorem Stalks.iso (t : Stalks D u) (s : Stalks D w) (l : E ≃ₗ[R] E')
    (a : G ⟶ L) (i : ∀ y, u y ≫ a = w (l y)) : IsIso a := by
  apply (AbPoint.iso_iff a).mpr
  intro x
  obtain ⟨v,hv⟩ := t x
  obtain ⟨z,hz⟩ := s x
  have e : ⇑(AbPoint.map x a) = ⇑z ∘ (l.rTensor (D.stalk x).A) ∘ v.symm := by
    funext y
    obtain ⟨y,rfl⟩ := v.surjective y
    rw [Function.comp_apply,Function.comp_apply,AddEquiv.symm_apply_apply]
    exact (through (D.stalk x) l.toLinearMap a i v z hv hz y).symm
  rw [e]
  exact z.bijective.comp ((l.rTensor (D.stalk x).A).bijective.comp v.symm.bijective)

theorem Realizes.iso (B : Model R P F) (t : Realizes B u) (l : E ≃ₗ[R] E')
    (a : G ⟶ L) [IsIso a] (i : ∀ y, u y ≫ a = w (l y)) :
    Realizes B w := by
  obtain ⟨v,hv⟩ := t
  let b := AddEquiv.ofBijective (AbPoint.apply P a)
    ((ConcreteCategory.bijective_of_isIso (P.map a)))
  refine ⟨(l.symm.rTensor B.A).toAddEquiv.trans (v.trans b),fun y z => ?_⟩
  change AbPoint.apply P a (v (l.symm.rTensor B.A (y ⊗ₜ[R] z))) = _
  rw [LinearEquiv.rTensor_tmul,hv,← apply_comp,i,LinearEquiv.apply_symm_apply]
end Oka.Grauert.FibreTensor
