import ANNS.ChapterIII.CartierExact

noncomputable section

open CategoryTheory TopologicalSpace
open ANNS.ChapterII ANNS.ChapterII.Ringed ANNS.ChapterIII.ComplexGeometry
open AnalyticGeometry AnalyticGeometry.Fractions
open scoped AnalyticGeometry.Cartier

variable {R : LocRingSpC} (h : IsComplexSpace R) (x : R.space)

example : (Fractions.presheaf R).stalk x ≃+* Q R x :=
  stalkEquivSpace h x

example : (Cartier.presheaf R).stalk x ≃* Cartier.Fiber R x :=
  Cartier.quotientStalk h x

example : (Cartier.sequence R).ShortExact := Cartier.shortExact R
