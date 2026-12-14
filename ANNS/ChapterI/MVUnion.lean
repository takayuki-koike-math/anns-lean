module

public import ANNS.ChapterI.SubcomplexChainEmbedding
public import Mathlib.Algebra.Homology.HomologySequence
public import Mathlib.CategoryTheory.Abelian.CommSq

/-! # Simplicial chains on a union of subcomplexes
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
open Set Function CategoryTheory CategoryTheory.Limits HomologicalComplex
open scoped Simplicial Classical
universe u v w

namespace ANNS.MayerVietoris

variable {C : Type v} [Category.{w} C] [Abelian C] [HasCoproducts.{u} C]
  {X : SSet.{u}} (R : C) (A B : X.Subcomplex)

abbrev chains := (A : SSet).chainComplex R

variable {A B} in
abbrev incl (h : A ≤ B) : chains R A ⟶ chains R B :=
  SSet.chainComplexMap (SSet.Subcomplex.homOfLE h) R

abbrev fstIn : chains R (A ⊓ B) ⟶ chains R A := incl R inf_le_left
abbrev sndIn : chains R (A ⊓ B) ⟶ chains R B := incl R inf_le_right
abbrev fstOut : chains R A ⟶ chains R (A ⊔ B) := incl R le_sup_left
abbrev sndOut : chains R B ⟶ chains R (A ⊔ B) := incl R le_sup_right

variable {A B} in
theorem inj_incl (h : A ≤ B) (n : ℕ) (s : (A : SSet) _⦋n⦌) :
    (A : SSet).ιChainComplex s ≫ (incl R h).f n =
      (B : SSet).ιChainComplex ⟨s.val,h _ s.property⟩ :=
  SSet.ι_chainComplexMap_f _ _ _ _ s

theorem square :
    fstIn R A B ≫ fstOut R A B = sndIn R A B ≫ sndOut R A B := by
  ext n : 1
  apply SSet.chainComplex_hom_ext
  intro s
  simp only [comp_f, fstIn,sndIn,fstOut,sndOut,← Category.assoc,inj_incl]

theorem legs_ext (n : ℕ) {Z : C} {f g : (chains R (A ⊔ B)).X n ⟶ Z}
    (ha : (fstOut R A B).f n ≫ f = (fstOut R A B).f n ≫ g)
    (hb : (sndOut R A B).f n ≫ f = (sndOut R A B).f n ≫ g) : f = g := by
  apply SSet.chainComplex_hom_ext
  rintro ⟨s,hs⟩
  rcases (show s ∈ A.obj _ ∨ s ∈ B.obj _ from hs) with h|h
  · have e := congrArg (fun k ↦ (A : SSet).ιChainComplex ⟨s,h⟩ ≫ k) ha
    simp only [fstOut,← Category.assoc,inj_incl] at e
    exact e
  · have e := congrArg (fun k ↦ (B : SSet).ιChainComplex ⟨s,h⟩ ≫ k) hb
    simp only [sndOut,← Category.assoc,inj_incl] at e
    exact e

end ANNS.MayerVietoris
