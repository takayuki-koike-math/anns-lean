module

public import ANNS.ChapterIII.ChernAsCurrent

/-! # ANNS III.2.139–140. Chern currents of singular metrics and their globally exact correction -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 220000

open Set Filter Function
open scoped Topology Classical
namespace ANNS.ChapterIII.ComplexGeometry.DivisorMetric

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent
open AnalyticGeometry AnalyticGeometry.Integration.Lelong
open Plurisubharmonic Plurisubharmonic.Poles Plurisubharmonic.Representation
open MeasureTheory
open scoped ContDiff Manifold ComplexOrder ComplexConjugate
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5400
variable {n : ℕ} {Ω : Opens (H n)} {f : H n → ℂ}

open HolBundle HolBundle.Presentation
open KodairaEmbedding (Global ev evalFrame eval_good eval_zero_iff)
variable {X : Type} [TopologicalSpace X] {A : Atlas X} {L : HolBundle.Object A 1}
    (s : Global L) (h : L.data.Metric) (a b : L.data.Display) {x : X}

open CurrentDR LocalDolbeault Bidegree Bidegree.WithFrame Bidegree.WithFrame.Connection
open Plurisubharmonic.PotentialCurrent
open scoped TensorProduct

open OrderedCech OrderedCech.Comparison OrderedCech.TopologicalComparison
attribute [local instance] OrderedCech.has_ext

variable (g : L.data.SingularMetric)

def primitiveChern : Forms L.data 1 :=
  CurrentDR.primitive (P:=L.data) (u:=g.correction) g.integrable

def singularChern : Closed L.data 2 :=
  smoothChern g.reference + boundary L.data 1 (primitiveChern g)

theorem primitiveChern_read :
    (boundary L.data 1 (primitiveChern g)).val.val a =
      dd a.domain (g.correction ∘ a.e.symm) := rfl

theorem singularChern_decomposition :
    (singularChern g).val.val a = curvature g.reference a +
      dd a.domain (g.correction ∘ a.e.symm) :=
  congrArg₂ (· + ·) (smoothChern_read g.reference a) (primitiveChern_read a g)

theorem singularChern_read :
    (singularChern g).val.val a = normalize • g.curvature a := by
  rw [singularChern_decomposition,SingularMetric.curvature_decomposition,smul_add,curvature,dd_eq]

theorem singularChern_eq {g g' : L.data.SingularMetric} (he : g.Equivalent g') :
    singularChern g = singularChern g' := by
  apply Subtype.ext
  apply Subtype.ext
  funext d
  rw [singularChern_read,singularChern_read,he.curvature_eq d]

def chernImage (L : HolBundle.Object A 1) [T2Space X] [ParacompactSpace X] :
    Cohomology L.data 2 :=
  comparison L.data 1 ((deRhamTwo (X:=TopCat.of X) L.data).symm
    (realC1 (X:=TopCat.of X) L.data))

theorem class_singular [T2Space X] [ParacompactSpace X] :
    ofClosed L.data 2 (singularChern g) = chernImage L :=
  (exact_add L.data (k:=1) (smoothChern g.reference) (primitiveChern g)).trans
    (class_smooth g.reference)


end ANNS.ChapterIII.ComplexGeometry.DivisorMetric
