module

public import Oka.HyperTermCoordinates

/-! The genuine first-page differential identifies with the transported cochain differential. -/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits HomologicalComplex Pretriangulated Triangulated ComposableArrows ZeroObject
open scoped Classical
namespace Oka.Grauert.Hyper.Terms
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 172000
universe v u v' u' w w'
variable {C : Type u} [Category.{v} C] [Abelian C]
variable {D : Type u'} [Category.{v'} D] [Abelian D]
variable {X Y : C} (F : C ⥤ D) [F.Additive]
variable [HasDerivedCategory.{w} C] [HasDerivedCategory.{w'} D] [EnoughInjectives C]
variable (K : CochainComplex.Plus C) (l : ℤ)
variable {p p' : ℤ} (h : p+1 = p') (q : ℤ)

@[reassoc]
theorem first_jump :
    ((first F K l).page 1).d (p,q) (p',q) ≫ (frame F K l p' q).hom =
      (frame F K l p q).hom ≫ jump F (pair l h) (total_succ l h q) K := by
  let W := pair l h
  have t : W.b = (core l).i₂ (p',q) := by dsimp [W,pair,core]; lia +mbtc
  rw [frame_eq F K l p' q W.a W.b rfl t W.left W.tgt,
    frame_eq F K l p q W.b W.c rfl rfl W.right W.src]
  have g := (spectral F K).spectralSequence_first_page_d_eq (core l)
    (p,q) (p',q) (step_rel h q) W.a W.b W.c rfl rfl rfl
    (p+q+l) (p'+q+l) rfl (total_succ l h q)
  unfold first
  rw [g,Iso.trans_hom,Iso.trans_hom,jump]
  simp only [assoc,Iso.inv_hom_id_assoc,Iso.hom_inv_id_assoc]

def changeSlot : slot F (p+l) (p+q+l) ≅ slot F (p'+l) (p'+q+l) :=
  transport F (pair l h) (total_succ l h q)

theorem first_right :
    ((first F K l).page 1).d (p,q) (p',q) ≫ (frame F K l p' q).hom =
      (frame F K l p q).hom ≫ (changeSlot F l h q).hom.app (K.obj.X (p+l)) ≫
        (slot F (p'+l) (p'+q+l)).map (K.obj.d (p+l) (p'+l)) := by
  rw [first_jump F K l h q,jump_eq]
  rfl

theorem first_left :
    ((first F K l).page 1).d (p,q) (p',q) ≫ (frame F K l p' q).hom =
      (frame F K l p q).hom ≫ (slot F (p+l) (p+q+l)).map (K.obj.d (p+l) (p'+l)) ≫
        (changeSlot F l h q).hom.app (K.obj.X (p'+l)) := by
  rw [first_jump F K l h q,jump_eq']
  rfl
end Oka.Grauert.Hyper.Terms
