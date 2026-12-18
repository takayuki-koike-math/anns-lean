module

public import Oka.HyperTermTrivialize

/-! One coherent choice over all columns turns the first-page differentials into the images of the original differentials. -/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits HomologicalComplex Pretriangulated Triangulated ComposableArrows ZeroObject
open scoped Classical
namespace Oka.Grauert.Hyper.Terms
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 162000
universe v u v' u' w w'
variable {C : Type u} [Category.{v} C] [Abelian C]
variable {D : Type u'} [Category.{v'} D] [Abelian D]
variable {X Y : C} (F : C ⥤ D) [F.Additive]
variable [HasDerivedCategory.{w} C] [HasDerivedCategory.{w'} D] [EnoughInjectives C]
variable (K : CochainComplex.Plus C) (l : ℤ)
variable {p p' : ℤ} (h : p+1 = p') (q : ℤ)
variable {G : C ⥤ D} (b : slot F (0+l) (0+q+l) ≅ G)

def align (p : ℤ) : slot F (p+l) (p+q+l) ≅ G :=
  line (fun t => slot F (t+l) (t+q+l)) (fun e => changeSlot F l e q) p ≪≫ b

theorem align_step :
    changeSlot F l h q ≪≫ align F l q b p' = align F l q b p := by
  rw [align,← Iso.trans_assoc,
    line_step (fun t => slot F (t+l) (t+q+l)) (fun e => changeSlot F l e q) h]
  rfl

@[reassoc]
theorem align_app (X : C) :
    (changeSlot F l h q).hom.app X ≫ (align F l q b p').hom.app X =
      (align F l q b p).hom.app X :=
  congrArg (fun α => α.hom.app X) (align_step F l h q b)

def identify (p : ℤ) :
    ((first F K l).page 1).X (p,q) ≅ G.obj (K.obj.X (p+l)) :=
  frame F K l p q ≪≫ (align F l q b p).app (K.obj.X (p+l))

include h in
@[reassoc]
theorem identify_d :
    ((first F K l).page 1).d (p,q) (p',q) ≫ (identify F K l q b p').hom =
      (identify F K l q b p).hom ≫ G.map (K.obj.d (p+l) (p'+l)) := by
  simp only [identify,Iso.trans_hom,Iso.app_hom]
  rw [← assoc,first_left F K l h q,assoc,assoc,align_app,assoc,NatTrans.naturality]
end Oka.Grauert.Hyper.Terms
