module

public import ANNS.ChapterIII.DivisorRepresentative
public import ANNS.ChapterIII.DirectDivisorIntegration

/-! # ANNS III.2.139. Equation (195) for the directly constructed divisor current. -/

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

open AnalyticGeometry.Integration AnalyticGeometry.Integration.DivisorCurrent
open AnalyticGeometry.Integration.Lelong.LocalFormula
open AnalyticGeometry.Integration.Source (Centers Test)
variable (g : (divisorBundle D).data.Metric) (r : A.Pure n) (q : X)
    (C : Centers A.manifold (chartDim r)) (K : CompactExhaustion X)
    {T₀ : StrongDual ℂ (Test A.manifold (chartDim r) C K ((n-1)*2))}

/-- Equation (195) in each adapted frame, evaluated on the canonical sum. -/
theorem formula_195_direct (u : Adapted D) :
    let d := adaptedWindow D r q u
    ReadsCurrent A.manifold (chartDim r) C K
      (RegularIntegration.divisor A.manifold (chartDim r) C K D) q
      (curvature g d + dd d.domain (logD D g ∘ d.e.symm)) :=
  formula_195 D g r q C K (RegularIntegration.divisor_isIntegral _ _ _ _ D) u

theorem lemma_2_139_direct :
    let T := RegularIntegration.divisor A.manifold (chartDim r) C K D
    CurrentDR.Integrable (divisorBundle D).data (logD D g) ∧
    (∀ y : X,∃ u : Adapted D, y ∈ (adaptedWindow D r y u).base ∧
      ReadsCurrent A.manifold (chartDim r) C K T y
        ((intrinsicD D).val.val (adaptedWindow D r y u))) ∧
    intrinsicD D - smoothChern g = CurrentDR.boundary (divisorBundle D).data 1
      (CurrentDR.primitive (logD_integrable D g)) ∧
    CurrentDR.ofClosed (divisorBundle D).data 2 (intrinsicD D) = imageD D :=
  lemma_2_139 D g r C K (RegularIntegration.divisor_isIntegral _ _ _ _ D)

end ANNS.ChapterIII.ComplexGeometry.DivisorMetric
