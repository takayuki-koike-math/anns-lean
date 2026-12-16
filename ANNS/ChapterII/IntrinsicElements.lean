module

public import ANNS.ChapterII.IntrinsicLocalBoundary

/-! # ANNS II.3.74. A signed lift formula for complexes of modules. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.SheafModules.CompactMV.Intrinsic

universe u
open HomologicalComplex
open MayerVietoris (signed)
namespace Elements


variable {Λ : Type u} [Ring Λ] {A B C D : CochainComplex (ModuleCat.{u} Λ) ℕ}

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


def classOf (L : CochainComplex (ModuleCat.{u} Λ) ℕ) (q : ℕ) (c : L.X q)
    (hc : L.d q (q+1) c = 0) : L.homology q :=
  L.homologyπ q (L.cyclesMk (i := q) c (q+1) (by simp) hc)

theorem fst (i : ℕ) (x : B.X i) (y : C.X i) :
    (biprod.fst : B ⊞ C ⟶ B).f i (pair (B := B) (C := C) i x y) = x := by
  rw [pair,map_add]
  have e : (biprod.fst : B ⊞ C ⟶ B).f i ((biprod.inl : B ⟶ B ⊞ C).f i x) = x :=
    ConcreteCategory.congr_hom (congrArg (fun t : B ⟶ B ↦ t.f i) biprod.inl_fst) x
  have f : (biprod.fst : B ⊞ C ⟶ B).f i ((biprod.inr : C ⟶ B ⊞ C).f i y) = 0 :=
    ConcreteCategory.congr_hom (congrArg (fun t : C ⟶ B ↦ t.f i) biprod.inr_fst) y
  rw [e,f,add_zero]

theorem snd (i : ℕ) (x : B.X i) (y : C.X i) :
    (biprod.snd : B ⊞ C ⟶ C).f i (pair (B := B) (C := C) i x y) = y := by
  rw [pair,map_add]
  have e : (biprod.snd : B ⊞ C ⟶ C).f i ((biprod.inl : B ⟶ B ⊞ C).f i x) = 0 :=
    ConcreteCategory.congr_hom (congrArg (fun t : B ⟶ C ↦ t.f i) biprod.inl_snd) x
  have f : (biprod.snd : B ⊞ C ⟶ C).f i ((biprod.inr : C ⟶ B ⊞ C).f i y) = y :=
    ConcreteCategory.congr_hom (congrArg (fun t : C ⟶ C ↦ t.f i) biprod.inr_snd) y
  rw [e,f,zero_add]

end Elements

end ANNS.ChapterII.SheafModules.CompactMV.Intrinsic
