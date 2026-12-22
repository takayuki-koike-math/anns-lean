import ANNS.ChapterIII.PicardExponential

noncomputable section

open CategoryTheory ANNS.ChapterII ANNS.ChapterII.Ringed ANNS.ChapterIII
open ComplexGeometry.AnalyticGeometry.Picard
open OrderedCech OrderedCech.Comparison
open scoped ContinuousAtlas
attribute [local instance] has_ext

variable {R : LocRingSpC} (h : ComplexGeometry.IsComplexSpace R)
    (L M : Classes R)

example : (sequence h).ShortExact := formula_192 h

example : c1 h L = c1 h M ↔ forget h L = forget h M :=
  c1_eq_iff h L M

example : L ∈ Pic0 h ↔ ∃ x,toPic h x = L := c1_iff h L

example (x : Hs (O R) 1) :
    (formula_194 h).symm (QuotientAddGroup.mk x) = periodMap h x :=
  formula_194_mk h x

example (a : Hs (Z R) 2) (ha : Sheaf.H.map (integers R) 2 a = 0) :
    ∃ L : Classes R,c1 h L = a := (obstruction_iff h a).mp ha
