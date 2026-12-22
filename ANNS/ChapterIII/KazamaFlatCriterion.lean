module

public import ANNS.ChapterIII.KazamaDoublePotential
public import ANNS.ChapterIII.KazamaTheorem
public import ANNS.ChapterIII.UnitaryLineCriterion

/-! # ANNS III.2.203. The double potential criterion and unitary flatness on the punctured suspension -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Kazama.Suspension.Punctured

set_option backward.defeqAttrib.useBackward true
open Set Filter Function Metric ANNS Topology
open scoped Topology
open ANNS.AnnularCauchy Oka.Cauchy
variable {U V : Opens ℂ} {r R s t ρ : ℝ} {u z w a : ℂ}
variable {F G : ℂ × ℂ → ℂ}
open ComplexGeometry ComplexTangent
variable (A : Windows a) (hu : ‖u‖ = 1) {x y : ℂ × ℂ}
open ANNS.ChapterII.Ringed ComplexGeometry.AnalyticGeometry
open Oka.Transfer ANNS.ChapterIII.SectionTopology ANNS.ChapterIII.Bumping
open scoped ANNS.ChapterIII.SectionTopology
variable {W L : Opens (Total A hu)}
variable (c : Circular U)
open ANNS.ChapterIII.Coherence
attribute [local instance] sheafModule
open OpenModel
set_option maxRecDepth 5700

open HolBundle HolBundle.Presentation HolBundle.Presentation.Dolbeault.ScalarForms.Smooth
open AnalyticGeometry.Potentials.FlatLines
attribute [local instance] ANNS.ChapterII.OrderedCech.has_ext

theorem double_iff (k : Nonresonant u) :
    Flatness.DoubleLemma (model A hu) ↔ Bound u :=
  potential_iff_bound A hu k

theorem flat_iff (d : Bound u) (L : HolBundle.Object (model A hu) 1) :
    HasFlatStructure L ↔ Flatness.realFirst L = 0 :=
  Flatness.proposition_2_131 L (potential_of_bound A hu d)

theorem flat_iff_cast (d : Bound u) (L : HolBundle.Object (model A hu) 1) :
    let _ := (model A hu).locallyCompact
    SpaceBundle.Flat.definition_2_123 (model A hu).object L.sheaf 1 ↔
      Sheaf.H.map (integersReal (TopCat.of (M A hu))) 2
        (Presentation.c1 (X := TopCat.of (M A hu)) L.data) = 0 :=
  flat_iff A hu d L

def Criterion (θ : ℝ) : Prop :=
  (Flatness.DoubleLemma (model A (phase_norm θ)) ↔ Bound (phase θ)) ∧
    (Bound (phase θ) → ∀ L : HolBundle.Object (model A (phase_norm θ)) 1,
      HasFlatStructure L ↔ Flatness.realFirst L = 0)

theorem both {θ : ℝ} (h : Irrational θ) : Criterion A θ :=
  ⟨double_iff A (phase_norm θ) (regular h),flat_iff A (phase_norm θ)⟩

theorem both_of_norm (ha : 1 < ‖a‖) {θ : ℝ} (h : Irrational θ) :
    Criterion (BaseCurve.windows ha) θ :=
  both (BaseCurve.windows ha) h

end ANNS.ChapterIII.Kazama.Suspension.Punctured
