import ANNS.ChapterIII.FlatLineUniqueness

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2050000

open ANNS.ChapterII ANNS.ChapterII.Ringed OrderedCech.Comparison
open ANNS.ChapterIII.ComplexGeometry AnalyticGeometry Potentials.FlatLines
open HolBundle CategoryTheory

section Space

variable {R : LocRingSpC} [CompactSpace R.space] (h : IsComplexSpace R)
  {M : Modules.Mod R.space.toRingedSpace}

include h in
example {x y : Hs (loc R) 1} (e : sheafI R x = sheafI R y) : x = y :=
  sheaf_injective h e

include h in
example (i : Modules.Invertible M) (f : SpaceBundle.Flat.definition_2_123 R M 1) :
    ∃! x, sheafI R x = Descent.lineClass M i :=
  (sheaf_unique h i).mp f

end Space

example {X : Type} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
    [CompactSpace X] {A : Atlas X} (L : Object A 1) (h : HasFlatStructure L) :
    ∃! x, sheafI A.object x = Line.picardIso A (bundleClass L) :=
  (holomorphic_line_iff L).mp h
