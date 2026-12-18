module

public import Oka.FibreTensorIso
public import Oka.FibreTensorCopies

/-! A finite free coefficient module commutes with cohomology using only the tensor descriptions at the stalks. This needs no flatness of the original sheaf. -/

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

attribute [local instance] HasFiniteBiproducts.of_hasFiniteProducts
variable {D : Action R F q} {u : E → (F ⟶ G)}

theorem Action.scalar_stalks (D : Action R F q) : Stalks D D.scalar := by
  intro x
  refine ⟨(TensorProduct.lid R (D.stalk x).A).toAddEquiv.trans (D.stalk x).e,fun y z => ?_⟩
  exact (D.at_point x y z).symm

theorem Action.scalar_coh (D : Action R F q) : Realizes D.coh D.scalar := by
  refine ⟨(TensorProduct.lid R D.coh.A).toAddEquiv.trans D.coh.e,fun y z => ?_⟩
  exact (D.on_coh y z).symm

theorem Stalks.basis (t : Stalks D u) {n : ℕ} (b : Module.Basis (Fin n) R E) :
    Realizes D.coh u := by
  let a : copies F n ⟶ G := row (fun i => u (b i))
  have h (y : Fin n → R) : columns n D.scalar y ≫ a = u (b.equivFun.symm y) := by
    unfold columns a
    rw [multiply,Module.Basis.equivFun_symm_apply,t.sum]
    exact Finset.sum_congr rfl (fun i _ => (t.smul _ _).symm)
  have : IsIso a := (columns_stalks n D.scalar_stalks).iso t b.equivFun.symm a h
  exact Realizes.iso D.coh (columns_coh n D.scalar_coh) b.equivFun.symm a h

theorem Stalks.free [Nontrivial R] (t : Stalks D u) [Module.Finite R E] [Module.Free R E] :
    Realizes D.coh u :=
  t.basis (Module.finBasis R E)
end Oka.Grauert.FibreTensor
