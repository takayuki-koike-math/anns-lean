module

public import Oka.HyperTermRow
public import Oka.HyperShiftNatural

/-! The first hypercohomology spectral sequence, with the differential and the second page in terms of classical derived functors. -/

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
attribute [local instance] Horseshoe.derived_additive

def anchor (q : ℕ) : slot F (0+l) (0+(q:ℤ)+l) ≅ F.rightDerived q :=
  singleComparisonAt F _ _ q (by omega)

def entry (p : ℤ) (q : ℕ) :
    ((first F K l).page 1).X (p,q) ≅ (F.rightDerived q).obj (K.obj.X (p+l)) :=
  identify F K l q (anchor F l q) p

@[reassoc]
theorem entry_d {p p' : ℤ} (h : p+1 = p') (q : ℕ) :
    ((first F K l).page 1).d (p,q) (p',q) ≫ (entry F K l p' q).hom =
      (entry F K l p q).hom ≫ (F.rightDerived q).map (K.obj.d (p+l) (p'+l)) :=
  identify_d F K l h q (anchor F l q)

abbrev row (q : ℕ) := applied K (F.rightDerived q)

def rowHomology (p : ℤ) (q : ℕ) :
    ((sequence F K l).page 2).X (p,q) ≅ (row F K q).homology (p+l) :=
  rowIso F K l q (anchor F l q) p

def rowAt (i : ℤ) (q : ℕ) :
    ((sequence F K l).page 2).X (i-l,q) ≅ (row F K q).homology i := by
  have e := rowHomology F K l (i-l) q
  rw [sub_add_cancel] at e
  exact e

theorem zero_iff (p : ℤ) (q : ℕ) :
    IsZero (((sequence F K l).page 2).X (p,q)) ↔ (row F K q).ExactAt (p+l) :=
  (rowHomology F K l p q).isZero_iff.trans (exactAt_iff_isZero_homology ..).symm
end Oka.Grauert.Hyper.Terms
