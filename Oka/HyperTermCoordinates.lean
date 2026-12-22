module

public import Oka.HyperTermTransport

/-! Coordinate-free comparison with the first page for arbitrary representatives of its endpoints. -/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits HomologicalComplex Pretriangulated Triangulated ComposableArrows ZeroObject
open scoped Classical
namespace Oka.Grauert.Hyper.Terms
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 152000
universe v u v' u' w w'
variable {C : Type u} [Category.{v} C] [Abelian C]
variable {D : Type u'} [Category.{v'} D] [Abelian D]
variable {X Y : C} (F : C ⥤ D) [F.Additive]
variable [HasDerivedCategory.{w} C] [HasDerivedCategory.{w'} D] [EnoughInjectives C]
variable (K : CochainComplex.Plus C) (l : ℤ)
variable {p p' : ℤ} (h : p+1 = p') (q : ℤ)

include h in
def pair : Adjacent (p+l) (p'+l) where
  a := (-p'-l : ℤ)
  b := (-p-l : ℤ)
  c := (-p-l+1 : ℤ)
  left := by simp; omega
  right := by simp
  src := one_band p l
  tgt := by
    rw [show -p-l = -p'-l+1 by omega]
    exact one_band p' l
  succ := by omega

def frame (p q : ℤ) :
    ((first F K l).page 1).X (p,q) ≅ (slot F (p+l) (p+q+l)).obj (K.obj.X (p+l)) :=
  pageOneSingle F K l p q

theorem frame_eq (p q : ℤ) (a b : EInt)
    (ha : a = (core l).i₁ (p,q)) (hb : b = (core l).i₂ (p,q))
    (v : a ≤ b) (w : singletonBand a b (p+l)) :
    frame F K l p q =
      (spectral F K).spectralSequenceFirstPageXIso (core l)
        (p,q) a b ha hb (p+q+l) rfl ≪≫ readout F K v w (p+q+l) := by
  subst a b
  ext
  simp only [frame,pageOneSingle,pageOneWindow,readout,Iso.trans_hom]
  erw [Iso.trans_hom,assoc]
  rfl

include h in
theorem step_rel : (ComplexShape.up' (⟨(1:ℤ),1-1⟩ : ℤ × ℤ)).Rel (p,q) (p',q) := by
  rw [ComplexShape.up'_Rel]
  ext <;> simp [h]

include h in
theorem total_succ : p+q+l+1 = p'+q+l := by omega
end Oka.Grauert.Hyper.Terms
