import ANNS.ChapterIII.GluedBlowupIdeal

section Example0
open CategoryTheory AlgebraicGeometry Set
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC
open ANNS.ChapterIII.ComplexGeometry ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry
open ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution
open Modification Cartier Cartier.Pullback PointBlowup IsLocalRing StrictBlowup ANNS.ChapterIII.Coherence
open scoped ENat
set_option autoImplicit false
noncomputable section
variable {R T : LocRingSpC} {x : R.space} {π : T ⟶ R} {y : T.space} {n : ℕ}
variable {S L : LocRingSpC} {I : DefiningIdeal R} {W : Set R.space}

open StrictBlowup.Product
variable {J : DefiningIdeal T}

open TopologicalSpace
variable {Z : Set R.space}

example (hi : Generated I) (h : IsComplexSpace R) (hr : Reduced R)
    (hd : Dense I.supportᶜ) : Admits I :=
  hi.admits h hr hd

example (h : IsComplexSpace R) (hr : Reduced R)
    (hi : LocallyFinitelyGenerated I.asModule) (hd : Dense I.supportᶜ) (x : R.space) :
    ∃ U : Opens R.space, x ∈ U ∧ Generated (extendIdeal (inclusion R U) I) ∧
      Admits (extendIdeal (inclusion R U) I) := local_existence h hr hi hd x

example (h : IsComplexSpace R) (hr : Reduced R)
    (hz : Smooth R Z) (hd : Dense Zᶜ) (x : R.space) :
    ∃ U : Opens R.space, x ∈ U ∧ ∃ (T : LocRingSpC) (π : T ⟶ R.restrict U),
      Stage π ((inclusion R U).val.base ⁻¹' Z) ∧
      BlowsUp (vanishing (R.restrict U) ((inclusion R U).val.base ⁻¹' Z)) π :=
  local_stage h hr hz hd x

example (h : IsComplexSpace R) (hr : Reduced R)
    (hi : LocallyFinitelyGenerated I.asModule) (hd : Dense I.supportᶜ)
    (i : T ⟶ R) [LocallyRingedSpace.IsOpenImmersion i.val]
    (hs : I.support ⊆ range i.val.base) (hg : Generated (extendIdeal i I)) :
    Admits I := supported h hr hi hd i hs hg

end
end Example0

section Example1
open CategoryTheory AlgebraicGeometry Set
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC
open ANNS.ChapterIII.ComplexGeometry ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry
open ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution
open Modification Cartier Cartier.Pullback PointBlowup IsLocalRing StrictBlowup ANNS.ChapterIII.Coherence
open scoped ENat
set_option autoImplicit false
noncomputable section
variable {R T : LocRingSpC} {x : R.space} {π : T ⟶ R} {y : T.space} {n : ℕ}
variable {S L : LocRingSpC} {I : DefiningIdeal R} {W : Set R.space}

open StrictBlowup.Product
variable {J : DefiningIdeal T}

open TopologicalSpace
variable {Z : Set R.space}

open StrictBlowup.Gluing Reduction

example (h : IsComplexSpace R) (hr : Reduced R)
    (hi : LocallyFinitelyGenerated I.asModule) (hd : Dense I.supportᶜ) :
    ∃ (T : LocRingSpC) (π : T ⟶ R), Over π I.support ∧ BlowsUp I π :=
  StrictBlowup.Gluing.existence h hr hi hd

example (h : IsComplexSpace R) (hr : Reduced R) (hz : AnalyticSubset R Z)
    (hd : Dense Zᶜ) : Admits (vanishing R Z) :=
  StrictBlowup.Gluing.center h hr hz hd

example (h : IsComplexSpace R) (hr : Reduced R) (hz : Smooth R Z)
    (hd : Dense Zᶜ) :
    ∃ (T : LocRingSpC) (π : T ⟶ R), Stage π Z ∧ Over π Z ∧ BlowsUp (vanishing R Z) π :=
  StrictBlowup.Gluing.stage h hr hz hd

example (h : IsComplexSpace R) (hr : Reduced R)
    (hz : Smooth R Z) (hs : Z ⊆ singular R) :
    ∃ (T : LocRingSpC) (π : T ⟶ R),
      Steps π (singular R) 1 ∧ Over π Z ∧ BlowsUp (vanishing R Z) π :=
  StrictBlowup.Gluing.singular_step h hr hz hs

example (h : IsComplexManifold R) (hi : LocallyFinitelyGenerated I.asModule)
    (hn : NonzeroOnComponents I) (hz : Smooth R Z) (hs : Z ⊆ I.support) :
    ∃ (T : LocRingSpC) (π : T ⟶ R),
      Steps π I.support 1 ∧ Over π Z ∧ BlowsUp (vanishing R Z) π :=
  StrictBlowup.Gluing.support_step h hi hn hz hs

end
end Example1

section Example2
open CategoryTheory AlgebraicGeometry Set
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC
open ANNS.ChapterIII.ComplexGeometry ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry
open ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution
open Modification Cartier Cartier.Pullback PointBlowup IsLocalRing StrictBlowup ANNS.ChapterIII.Coherence
open scoped ENat
set_option autoImplicit false
noncomputable section
variable {R T : LocRingSpC} {x : R.space} {π : T ⟶ R} {y : T.space} {n : ℕ}
variable {S L : LocRingSpC} {I : DefiningIdeal R} {W : Set R.space}

open StrictBlowup.Product
variable {J : DefiningIdeal T}

example (h : IsComplexSpace R) (hr : Reduced R)
    (k : IsComplexSpace T) (rt : Reduced T) : Nonempty (Data R T) :=
  exists_data h hr k rt

example (P : Data R T) (l : IsComplexSpace L) (f : L ⟶ R) (g : L ⟶ T) :
    ∃! q : L ⟶ P.obj, q ≫ P.left = f ∧ q ≫ P.right = g :=
  P.universal l f g

example (P : Data R T) (Q : Data R S) (q : S ⟶ T)
    (d : BlowsUp J q) : BlowsUp (extendIdeal P.right J) (P.change Q q) :=
  P.blowsUp Q d

example (P : Data R T) (h : IsComplexSpace R) (f : R ⟶ T) :
    ClosedEmbedding.Presentation (P.graph h f) ∧
      AnalyticSubset P.obj (range (P.graph h f).val.base) :=
  ⟨P.closed h f,P.analytic h f⟩

example (a : Admits J) (h : IsComplexSpace R) (hr : Reduced R) (f : R ⟶ T)
    (hd : Dense (f.val.base ⁻¹' J.supportᶜ)) : Admits (extendIdeal f J) :=
  a.pull h hr f hd

end
end Example2
