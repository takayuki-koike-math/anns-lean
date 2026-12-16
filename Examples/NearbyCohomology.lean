import ANNS.ChapterII.FaceNeighborhoodPic

open CategoryTheory TopologicalSpace ANNS ANNS.ChapterII

noncomputable section

open SimplicialStars FaceNeighborhood Ringed Ringed.Descent Ringed.GeometricPic.Continuous
open OrderedCech OrderedCech.Comparison OrderedCech.TopologicalComparison
open CousinData CousinData.Flat Transition.FlatClass.Extension
attribute [local instance] has_ext enough

variable {X : TopCat.{0}} {ι : Type} {Z : Set X} (T : Triangulation X ι)
    {N : Opens X} (r : StrongRetraction Z N) (h : IsSubcomplex T Z)

example (G : Type) [AddCommGroup G] (q : ℕ) (x : Hs (GX (TopCat.of Z) G) q) :
    onOpens T G q N ((sheafRestriction T r G q).symm x) =
      (r.singular G q).symm (onSubcomplex T G q h x) :=
  extension_singular T r G q h x

example (L : Presented (TopCat.of Z) ℂˣ ℂ) :
    (pic T r).symm (ofData (atlas L.space)) =
      ofData (atlas (byRetraction r.retract L).space) :=
  pic_flat T r L
