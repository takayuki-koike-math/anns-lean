module

public import ANNS.ChapterII.DirectFineAcyclic
public import ANNS.ChapterII.DirectFineRows

/-! # ANNS II.3.102, last sentence. The four maps computed with a fine resolution -/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry

namespace ANNS.ChapterII.Ringed.Modules

universe u
open SheafModules

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 190000

variable {X Y : RingedSpace.{u}} (f : X ⟶ Y)

variable {A : Mod X}


open LerayFive

variable {K : CochainComplex (Mod X) ℕ} {a : A ⟶ K.X 0}

/-- A resolution with fine restrictions on inverse images of open sets. -/
structure FineResolution (K : CochainComplex (Mod X) ℕ) (a : A ⟶ K.X 0) : Prop where
  mono : Mono a
  first : ExactPair a (K.d 0 1)
  exact : ∀ i, K.ExactAt (i+1)
  fine : ∀ i, ∀ V : Opens Y, fineOn (inverseOpen f V) (K.X i)

variable [T2Space Y] [ParacompactSpace Y] (hf : IsClosedMap f.hom.base)
    (hT : ∀ V : Opens Y, T2Space (inverseOpen f V))
    (hP : ∀ V : Opens Y, ParacompactSpace (inverseOpen f V))
    (h : FineResolution f K a)

include hf hT hP h

theorem usable_of_fine : Usable (direct f) (sections Y ⊤) K a where
  mono := h.mono
  first := h.first
  exact := h.exact
  p1 i := composite_of_local f (fine_local_vanishing f hT hP (h.fine i)) ⊤
  p2 i := direct_of_local f (fine_local_vanishing f hT hP (h.fine i))
  p3 i := remark_3_102_p3 f hf (fine_of_top (h.fine i ⊤))

/-- The sequence constructed using the two initial rows of the chosen resolution
is exact, and its four arrows agree with those of II.3.101. -/
theorem remark_3_102_resolution :
    let u := usable_of_fine f hf hT hP h
    FiveTerm u.firstMap u.secondMap u.thirdMap u.fourthMap ∧
      u.firstMap = iota₁ f ⊤ A ∧ u.secondMap = edge f ⊤ A ∧
      u.thirdMap = transgression f ⊤ A ∧ u.fourthMap = iota₂ f ⊤ A :=
  ⟨(usable_of_fine f hf hT hP h).five_term,
    (usable_of_fine f hf hT hP h).arrows (direct_acyclic f ⊤)⟩

end ANNS.ChapterII.Ringed.Modules
