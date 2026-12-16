module

public import ANNS.ChapterII.CompactMVFineComparison

/-! # ANNS II.3.68–73. Cochain calculations for the signed biproduct. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.SheafModules

universe u

namespace CochainPair

variable {A B C D : CochainComplex AddCommGrpCat.{u} ℕ}

def pair (i : ℕ) (x : B.X i) (y : C.X i) : (B ⊞ C).X i :=
  (biprod.inl : B ⟶ B ⊞ C).f i x + (biprod.inr : C ⟶ B ⊞ C).f i y

theorem desc (f : B ⟶ D) (g : C ⟶ D) (i : ℕ) (x : B.X i) (y : C.X i) :
    (biprod.desc f (-g)).f i (pair (B := B) (C := C) i x y) = f.f i x - g.f i y := by
  rw [pair,map_add,sub_eq_add_neg]
  exact congrArg₂ (· + ·)
    (ConcreteCategory.congr_hom (congrArg (fun t : B ⟶ D ↦ t.f i) (biprod.inl_desc f (-g))) x)
    (ConcreteCategory.congr_hom (congrArg (fun t : C ⟶ D ↦ t.f i) (biprod.inr_desc f (-g))) y)

theorem lift (f : A ⟶ B) (g : A ⟶ C) (i : ℕ) (x : A.X i) :
    (biprod.lift f g).f i x = pair (B := B) (C := C) i (f.f i x) (g.f i x) := by
  rw [biprod.lift_eq]
  rfl

theorem d (i : ℕ) (x : B.X i) (y : C.X i) :
    (B ⊞ C).d i (i+1) (pair (B := B) (C := C) i x y) =
      pair (B := B) (C := C) (i+1) (B.d i (i+1) x) (C.d i (i+1) y) := by
  rw [pair,pair,map_add]
  exact congrArg₂ (· + ·)
    (ConcreteCategory.congr_hom ((biprod.inl : B ⟶ B ⊞ C).comm i (i+1)) x)
    (ConcreteCategory.congr_hom ((biprod.inr : C ⟶ B ⊞ C).comm i (i+1)) y)

end CochainPair

end ANNS.ChapterII.SheafModules
