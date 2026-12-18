import ANNS.ChapterIII.DivisorPullback

noncomputable section

open CategoryTheory TopologicalSpace Opposite
open ANNS.ChapterII ANNS.ChapterII.Ringed ANNS.ChapterIII.ComplexGeometry
open AnalyticGeometry AnalyticGeometry.Cartier AnalyticGeometry.Cartier.Pullback
open AnalyticGeometry.Cartier.Twist

variable {R T : LocRingSpC} (h : IsComplexSpace R) (k : IsComplexSpace T)
    {φ : T ⟶ R} {D : Cartier.Divisor R} {F : Cartier.Divisor T}

example (a : CanPull φ D) : ∃! E : Cartier.Divisor T, IsPull φ D E :=
  definition_2_70 h k a

example (a : IsPull φ D F) : inverseLine φ D ≅ Twist.sheaf F := lineIso h k a

example (a : IsPull φ D F) (hD : Effective D) :
    (lineIso h k a).hom.val.app (op ⊤) (pullGlobal φ (canonical hD)) =
      canonical (a.effective hD) := canonical_pull h k a hD

example (a : IsPull φ D F) (hD : Effective D) :
    ideal (a.effective hD) = extendIdeal φ (ideal hD) := a.ideal_eq hD

example (hD : Effective D) (p : (ideal hD).base) :
    ¬ CanPull (ideal hD).inclusionMap D := (own_support hD p).1

example (p : Full φ) : IsPull φ D (total h k p D) := isTotal h k p D
