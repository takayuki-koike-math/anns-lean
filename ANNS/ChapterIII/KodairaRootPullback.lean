module

public import ANNS.ChapterIII.KodairaRootForm
public import ANNS.ChapterIII.KodairaProjectiveForms

/-! # ANNS v1.2 pp.483–484. Pullback of the quotient Fubini–Study form to the original line bundle -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6400
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 260000

open CategoryTheory TopologicalSpace Opposite Set Filter
open scoped Topology Classical
namespace ANNS.ChapterIII.ComplexGeometry.KodairaEmbedding.RootForms

open ComplexTangent Atlas HolBundle HolBundle.Presentation
open Bidegree Bidegree.WithFrame Bidegree.WithFrame.Connection
open Plurisubharmonic Plurisubharmonic.Strict
open scoped ContDiff

variable {X : Type} [TopologicalSpace X] {A : Atlas X}
    (K L : HolBundle.Object A 1) {x : X} {m n : ℕ}


open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed
open ProjectiveAtlas ProjectiveMetric ProjectiveMetric.QuotientLine
open AnalyticGeometry HolBundle.Presentation.Hodge

variable {F : X → Space n} (hi : A.Immersion (standard n) F)

def asMap : TopCat.of X ⟶ TopCat.of (Space n) :=
  (Atlas.morphism hi.regular).val.base

/-- The same projective form, pulled back using the displays of the original L. -/
def fs : L.data.RealForms ⊤ 2 :=
  (dualLine n).data.pullReal L.data (F:=asMap hi) hi.regular
    ⊤ 2 ((QuotientLine.metric n).chernReal ⊤)

theorem system {σ : H (n+1) →ₗ[ℂ] Global L} (hs : BySections σ F) :
    ∃ k : L.data.Metric, k.IsPositive ∧ k.chernReal ⊤ = fs L hi := by
  let u := (bySections_iff.mp hs).pullbackIso
  exact ⟨_,MetricTransfer.positive (M:=dualLine n) (L:=L) hi u
    (QuotientLine.metric n) (QuotientLine.isPositive n),
    (MetricTransfer.pull_chern (X:=TopCat.of X) (Y:=TopCat.of (Space n)) (F:=asMap hi)
      (M:=dualLine n) (L:=L) hi u (QuotientLine.metric n)).symm⟩

theorem reframe_fs : reframe K L (fs K hi) = fs L hi :=
  reframe_pull (K:=K) (L:=L) (dualLine n) (F:=asMap hi) hi.regular _

variable [T2Space X] [ParacompactSpace X]

/-- In particular this applies to any embedding defined by sections of L^m.
The converse does not use completeness of the linear system. -/
theorem converse (hm : 0 < m) {σ : H (n+1) →ₗ[ℂ] Global (Line.power L m)}
    (hs : BySections σ F) :
    ∃ h : L.data.Metric, h.IsPositive ∧ h.chernReal ⊤ = (m:ℝ)⁻¹ • fs L hi := by
  obtain ⟨k,hk,hf⟩ := system (Line.power L m) hi hs
  let g := L.data.metric_exists.some
  refine ⟨rootMetric L g k,root_positive L g k hm hk,?_⟩
  rw [root_chern L g k hm,hf,reframe_fs]

end ANNS.ChapterIII.ComplexGeometry.KodairaEmbedding.RootForms
