import ANNS.ChapterIII.BundlesOnSpaces

noncomputable section

open CategoryTheory TopologicalSpace Set
open ANNS.ChapterII ANNS.ChapterII.Ringed ANNS.ChapterII.SheafModules
open ANNS.ChapterIII.ComplexGeometry
open ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry
open ANNS.ChapterIII.Coherence ANNS.ChapterIII.ComplexTangent
open SpaceBundle RankDescent Descent Descent.Frame
open scoped Classical

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {X : LocRingSpC} {r : ℕ} (h : IsComplexSpace X) (hr : Reduced X)

example : Function.Bijective (SpaceBundle.sections h hr r) :=
  proposition_2_58 h hr r

example (P Q : Object X r) :
    P.Isomorphic h Q ↔ Nonempty (P.sections ≅ Q.sections) :=
  Object.iso_sections h hr

example {M : Modules.Mod X.space.toRingedSpace} (hrank : Modules.Rank M r) :
    (SpaceBundle.classification h hr r).symm (ofModule hrank) =
      bundleClass h hr (ofData h (Frames.ofRank hrank).transition) :=
  SpaceBundle.classification_symm h hr hrank

example (P : Object X 0) :
    SpaceBundle.classification h hr 0 (bundleClass h hr P) = ofModule P.rank := rfl

example (L : Object X 1) :
    lineCech h hr (bundleClass h hr L) = L.A.frames.line.atlas.cech :=
  lineCech_apply h hr L

example (P : Object X r) (D : Opens X.space) :
    sec P.sections D ≃ P.Sec D :=
  P.values h hr D

open ANNS.ChapterIII.ComplexGeometry.Atlas.DoublePoint

example : ∃ g : Mat (power 1).object 1 ⊤, g ≠ 1 ∧
    ∀ x : (⊤ : Opens (power 1).object.space), SpaceBundle.eval (power 1).object x g = 1 :=
  SpaceBundle.nonreduced
