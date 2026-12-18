module

public import Oka.FlatConeProduct
public import Oka.HyperConeBalance

/-! Flatness for binary biproducts under any additive module-valued functor. -/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits
open scoped Classical
namespace Oka.Grauert.Hyper.Exchange
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 101000
universe v u
variable {C : Type u} [Category.{v} C] [Abelian C]
variable {R : Type} [CommRing R] (F : C ⥤ ModuleCat.{0} R) [F.Additive]
variable {M N : C}

theorem flat_biprod (p : Module.Flat R ↥(F.obj M)) (q : Module.Flat R ↥(F.obj N)) :
    Module.Flat R ↥(F.obj (M ⊞ N)) := by
  let i : (F.obj (M ⊞ N)) →ₗ[R] (F.obj M × F.obj N) :=
    (F.map biprod.fst).hom.prod (F.map biprod.snd).hom
  let r : (F.obj M × F.obj N) →ₗ[R] (F.obj (M ⊞ N)) :=
    (F.map biprod.inl).hom.coprod (F.map biprod.inr).hom
  have t : Module.Flat R (F.obj M × F.obj N) := Perfect.flat_product
  apply Module.Flat.of_retract i r
  have h := congrArg F.map (biprod.total (X := M) (Y := N))
  rw [F.map_add,F.map_comp,F.map_comp,F.map_id] at h
  exact LinearMap.ext fun x => congrArg (fun u => u.hom x) h
end Oka.Grauert.Hyper.Exchange
