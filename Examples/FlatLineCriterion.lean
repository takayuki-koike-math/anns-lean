import ANNS.ChapterIII.FlatLineCriterion

set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 280000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

open ANNS.ChapterIII.ComplexGeometry HolBundle Presentation
open Dolbeault.ScalarForms Smooth.Flatness
open AnalyticGeometry.Potentials.FlatLines

variable {X : Type} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
    {A : Atlas X} (L : Object A 1) {n : ℕ} {b : A.Pure n}

example (dd : DoubleLemma A) (h : realFirst L = 0) : HasFlatStructure L :=
  (proposition_2_131 L dd).mpr h

example (h : HasFlatStructure L) : realFirst L = 0 :=
  flat_implies_zero L h

example (h : Vanishes A) : HasFlatStructure L ↔ realFirst L = 0 :=
  first_vanishing L h

example [CompactSpace X] (g : Fundamental.Metric b) (hg : g.Kahler) :
    HasFlatStructure L ↔ realFirst L = 0 :=
  compact_kahler g L hg

example [CompactSpace X] (g : Fundamental.Metric b) (hg : g.Kahler)
    (h : realFirst L = 0) :
    ∃! x, sheafI A.object x = Line.picardIso A (bundleClass L) :=
  (holomorphic_line_iff L).mp ((compact_kahler g L hg).mpr h)
