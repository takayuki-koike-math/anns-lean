module

public import ANNS.ChapterIII.DivisorCanonicalRatio
public import ANNS.ChapterIII.DivisorSignedCurrent
public import ANNS.ChapterIII.SingularChernCurrent

/-! # ANNS III.2.139–140. The canonical section, its logarithm and the Chern current for every Weil divisor -/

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


open Cartier Cartier.Twist PairFrame
variable [T2Space X] [SecondCountableTopology X] (D : Weil.Divisor A.object)

abbrev divisorBundle := bundle A (ofWeil A.manifold D)

def representative (x : X) : (divisorBundle D).V x :=
  meromorphicSection (part_eff A.manifold D) (part_eff A.manifold (-D)) (parts A.manifold D) x

theorem off_support (hx : x ∉ Weil.support D) : representative D x ≠ 0 := by
  apply meromorphic_ne
  · rintro ⟨P,hP,hy⟩
    exact hx ⟨P,mt (part_zero _ _ _) hP,hy⟩
  rintro ⟨P,hP,hy⟩
  exact hx ⟨P,fun h => hP (part_zero _ _ P (neg_eq_zero.mpr h)),hy⟩

variable (g : (divisorBundle D).data.Metric)

def logD (x : X) := Real.log (g.form x (representative D x) (representative D x)).re

theorem logD_integrable : CurrentDR.Integrable (divisorBundle D).data (logD D g) :=
  locally_integrable (part_eff A.manifold D) (part_eff A.manifold (-D)) (parts A.manifold D) g

def metricD : (divisorBundle D).data.SingularMetric :=
  signedMetric (part_eff A.manifold D) (part_eff A.manifold (-D)) (parts A.manifold D) g

def currentD : CurrentDR.Closed (divisorBundle D).data 2 := singularChern (metricD D g)

theorem currentD_read (d : (divisorBundle D).data.Display) :
    (currentD D g).val.val d = curvature g d + dd d.domain (logD D g ∘ d.e.symm) :=
  singularChern_decomposition d (metricD D g)

theorem currentD_exact :
    currentD D g - smoothChern g =
      CurrentDR.boundary (divisorBundle D).data 1 (CurrentDR.primitive (logD_integrable D g)) :=
  add_sub_cancel_left (smoothChern g) _

def imageD : CurrentDR.Cohomology (divisorBundle D).data 2 := by
  let := A.locallyCompact
  exact chernImage (divisorBundle D)

theorem imageD_eq [ParacompactSpace X] : imageD D = chernImage (divisorBundle D) := rfl

theorem classD :
    CurrentDR.ofClosed (divisorBundle D).data 2 (currentD D g) = imageD D := by
  let := A.locallyCompact
  exact class_singular (metricD D g)


end ANNS.ChapterIII.ComplexGeometry.DivisorMetric
