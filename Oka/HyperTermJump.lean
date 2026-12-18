module

public import Oka.HyperTermSpectralMap

/-! A common pair of adjacent windows for computing, and transporting, a first differential. -/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits HomologicalComplex Pretriangulated Triangulated ComposableArrows ZeroObject
open scoped Classical
namespace Oka.Grauert.Hyper.Terms
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 159000
universe v u v' u' w w'
variable {C : Type u} [Category.{v} C] [Abelian C]
variable {D : Type u'} [Category.{v'} D] [Abelian D]
variable {X Y : C} (F : C ⥤ D) [F.Additive]
variable [HasDerivedCategory.{w} C] [HasDerivedCategory.{w'} D] [EnoughInjectives C]
variable {K L : CochainComplex.Plus C} (u : K ⟶ L)
variable {a b c : EInt} {i j : ℤ}

structure Adjacent (i j : ℤ) where
  a : EInt
  b : EInt
  c : EInt
  left : a ≤ b
  right : b ≤ c
  src : singletonBand b c i
  tgt : singletonBand a b j
  succ : i+1 = j

variable (W : Adjacent i j) {n m : ℤ} (e : n+1 = m)

def jump (K : CochainComplex.Plus C) :
    (slot F i n).obj (K.obj.X i) ⟶ (slot F j m).obj (K.obj.X j) :=
  (readout F K W.right W.src n).inv ≫
    (spectral F K).δ (homOfLE W.left) (homOfLE W.right) n m e ≫
      (readout F K W.left W.tgt m).hom

@[reassoc]
theorem jump_natural :
    (slot F i n).map (u.hom.f i) ≫ jump F W e L =
      jump F W e K ≫ (slot F j m).map (u.hom.f j) := by
  apply (cancel_epi (readout F K W.right W.src n).hom).mp
  have g := (spectralMap F u).comm n m e (homOfLE W.left) (homOfLE W.right)
  unfold jump
  rw [← assoc,← readout_natural,assoc,Iso.hom_inv_id_assoc,← assoc,← g,assoc,readout_natural]
  simp only [assoc,Iso.hom_inv_id_assoc]
end Oka.Grauert.Hyper.Terms
