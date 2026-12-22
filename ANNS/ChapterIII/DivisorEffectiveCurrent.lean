module

public import ANNS.ChapterIII.DivisorPointPairing
public import ANNS.ChapterIII.LocalDivisorMatching
public import ANNS.ChapterIII.DivisorManifoldChart

/-! # ANNS III.2.139–140. The singular metric of an effective Cartier divisor and the current with multiplicities -/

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

open Cartier Cartier.Twist
open Descent.Frame (sec resM)
variable (J : Cartier.Divisor A.object) (hJ : Effective J)

open AnalyticGeometry.Integration AnalyticGeometry.Integration.DivisorCurrent
open AnalyticGeometry.Integration.Lelong.LocalFormula
variable [T2Space X] [SecondCountableTopology X] (r : A.Pure n) (q : X)

open AnalyticGeometry.Integration.Source (Centers Test)
variable (C : Centers A.manifold (chartDim r)) (K : CompactExhaustion X)
    {T₀ : StrongDual ℂ (Test A.manifold (chartDim r) C K ((n-1)*2))}
    (hD : (bundle A J).data.Metric)


def singular : (bundle A J).data.SingularMetric :=
  attached (sectionD J hJ) hD (nondegenerate_section J hJ)

theorem positive : (singular J hJ hD).Semipositive :=
  semipositive (sectionD J hJ) hD (nondegenerate_section J hJ)

theorem fiber_off (d : (bundle A J).data.Display) (hx : x ∈ d.base)
    (hn : x ∉ Weil.support (toWeil A.manifold J)) (ξ η : ℂ) :
    (singular J hJ hD).form x (ξ • d.basisVector x 0) (η • d.basisVector x 0) =
      (ξ / coeff (sectionD J hJ) d x) * conj (η / coeff (sectionD J hJ) d x) :=
  fiber _ hD d (nondegenerate_section J hJ) hx (mt (support J hJ x).mp hn) ξ η

theorem reads_equation (e : Equation J)
    (ht : IsDivisorIntegral A.manifold (chartDim r) C K (toWeil A.manifold J) T₀) :
    let d := window J r q e
    ReadsCurrent A.manifold (chartDim r) C K T₀ q
      (dd d.domain (realLog (equation (sectionD J hJ) d))) := by
  rw [← zero_weil A.manifold hJ] at ht
  exact (window_equation J hJ r q e).matches _ ht

theorem reads_singular (e : Equation J)
    (ht : IsDivisorIntegral A.manifold (chartDim r) C K (toWeil A.manifold J) T₀) :
    ReadsCurrent A.manifold (chartDim r) C K T₀ q
      (normalize • (singular J hJ hD).curvature (window J r q e)) := by
  rw [singular,attached_current]
  exact reads_equation J hJ r q C K e ht

theorem effective_formula (e : Equation J)
    (ht : IsDivisorIntegral A.manifold (chartDim r) C K (toWeil A.manifold J) T₀) :
    let d := window J r q e
    ReadsCurrent A.manifold (chartDim r) C K T₀ q
      (curvature hD d + dd d.domain (logNorm (sectionD J hJ) hD ∘ d.e.symm)) := by
  dsimp only
  rw [← split _ _ _ (nondegenerate_section J hJ)]
  exact reads_equation J hJ r q C K e ht

end ANNS.ChapterIII.ComplexGeometry.DivisorMetric
