import ANNS.ChapterIII.PuncturedFlatness

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open TopologicalSpace Topology Function ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry
open ANNS.ChapterIII.Kazama ANNS.ChapterIII.Kazama.Suspension
open ANNS.ChapterIII.Kazama.Suspension.Punctured
open ANNS.ChapterIII.Kazama.Potentials
open ANNS.ChapterIII.ComplexTangent
open scoped Classical ANNS.ChapterIII.SectionTopology
attribute [local instance] sheafModule ANNS.ChapterII.OrderedCech.has_ext
variable {a u : ℂ} (A : Windows a) (hu : ‖u‖ = 1)

open ANNS.ChapterIII.ComplexGeometry ANNS.ChapterIII.ComplexGeometry.HolBundle
open ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Dolbeault.ScalarForms
open ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Dolbeault.ScalarForms.Smooth
open ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.FlatLines
open CategoryTheory
set_option maxHeartbeats 2500000
set_option maxRecDepth 5800

include A hu in
example (d : Bound u) (L : HolBundle.Object (model A hu) 1) :
    HasFlatStructure L ↔ Flatness.realFirst L = 0 := flat_iff A hu d L

example (d : Bound u) (L : HolBundle.Object (model A hu) 1) :
    let _ := (model A hu).locallyCompact
    SpaceBundle.Flat.definition_2_123 (model A hu).object L.sheaf 1 ↔
      Sheaf.H.map (Presentation.integersReal (TopCat.of (M A hu))) 2
        (Presentation.c1 (X := TopCat.of (M A hu)) L.data) = 0 :=
  flat_iff_cast A hu d L

example (ha : 1 < ‖a‖) {θ : ℝ} (h : Irrational θ) :
    (Flatness.DoubleLemma (model (BaseCurve.windows ha) (phase_norm θ)) ↔ Bound (phase θ)) ∧
      (Bound (phase θ) → ∀ L : HolBundle.Object (model (BaseCurve.windows ha) (phase_norm θ)) 1,
        HasFlatStructure L ↔ Flatness.realFirst L = 0) :=
  both_of_norm ha h
