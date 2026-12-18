module

public import Oka.HyperTermDiskDelta

/-! Transport between two shifts is given intrinsically by the connecting morphism on the identity disk. -/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits HomologicalComplex Pretriangulated Triangulated ComposableArrows ZeroObject
open scoped Classical
namespace Oka.Grauert.Hyper.Terms
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 155000
universe v u v' u' w w'
variable {C : Type u} [Category.{v} C] [Abelian C]
variable {D : Type u'} [Category.{v'} D] [Abelian D]
variable {X Y : C} (F : C ⥤ D) [F.Additive]
variable [HasDerivedCategory.{w} C] [HasDerivedCategory.{w'} D] [EnoughInjectives C]
variable {i j n m : ℤ} (W : Adjacent i j) (e : n+1 = m)

def bridge (X : C) : (slot F i n).obj X ≅ (slot F j m).obj X :=
  let _ := disk_jump F W e X
  (slot F i n).mapIso (sourceIso W.succ X).symm ≪≫
    asIso (jump F W e (disk W.succ X)) ≪≫ (slot F j m).mapIso (targetIso W.succ X)

@[reassoc]
theorem bridge_lift (K : CochainComplex.Plus C) (v : X ⟶ K.obj.X i) :
    (slot F i n).map v ≫ jump F W e K =
      (bridge F W e X).hom ≫ (slot F j m).map (v ≫ K.obj.d i j) := by
  have g := jump_natural F (diskLift W.succ K v) W e
  rw [lift_source,lift_target,Functor.map_comp,Functor.map_comp,assoc] at g
  simp only [bridge,Iso.trans_hom,Functor.mapIso_hom,Iso.symm_hom,asIso_hom]
  rw [assoc,assoc,← g,← Functor.map_comp_assoc,Iso.inv_hom_id,(slot F i n).map_id,id_comp]

theorem jump_eq (K : CochainComplex.Plus C) :
    jump F W e K =
      (bridge F W e (K.obj.X i)).hom ≫ (slot F j m).map (K.obj.d i j) := by
  simpa only [(slot F i n).map_id,id_comp] using bridge_lift F W e K (𝟙 _)

@[reassoc]
theorem bridge_natural (f : X ⟶ Y) :
    (slot F i n).map f ≫ (bridge F W e Y).hom =
      (bridge F W e X).hom ≫ (slot F j m).map f := by
  have g := bridge_lift F W e (disk W.succ Y) (f ≫ (sourceIso W.succ Y).inv)
  rw [disk_d,assoc,Iso.inv_hom_id_assoc,Functor.map_comp,Functor.map_comp,
    assoc,← assoc (bridge F W e X).hom] at g
  apply (cancel_mono ((slot F j m).map (targetIso W.succ Y).inv)).mp
  rw [← g]
  simp only [bridge,Iso.trans_hom,Functor.mapIso_hom,Iso.symm_hom,asIso_hom,assoc]
  rw [← Functor.map_comp,Iso.hom_inv_id,(slot F j m).map_id,comp_id]

theorem jump_eq' (K : CochainComplex.Plus C) :
    jump F W e K = (slot F i n).map (K.obj.d i j) ≫ (bridge F W e (K.obj.X j)).hom := by
  rw [jump_eq,bridge_natural]

def transport : slot F i n ≅ slot F j m :=
  NatIso.ofComponents (bridge F W e) (fun f => bridge_natural F W e f)
end Oka.Grauert.Hyper.Terms
