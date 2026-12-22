module

public import ANNS.ChapterIII.DivisorWeightDifference
public import ANNS.ChapterIII.DivisorSingularMetric

/-! # ANNS III.2.139–140. Lelong–Poincaré in each common frame with signed multiplicities -/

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

open Cartier Cartier.Twist Fractions
open Descent.Frame (sec resM)
variable {J E F : Cartier.Divisor A.object} {U : Opens X}

variable (hE : Effective E) (hF : Effective F) (eq : E / F = J)


open PairFrame
variable (hD : (bundle A J).data.Metric) (u : PairFrame E F)

open AnalyticGeometry.Integration AnalyticGeometry.Integration.DivisorCurrent
open AnalyticGeometry.Integration.Lelong.LocalFormula
variable [T2Space X] [SecondCountableTopology X] (r : A.Pure n) (q : X)


open AnalyticGeometry.Integration.Source (Centers Test)
variable (C : Centers A.manifold (chartDim r)) (K : CompactExhaustion X)
    {T₀ : StrongDual ℂ (Test A.manifold (chartDim r) C K ((n-1)*2))}

theorem reads_local (v : Equation E) {Ω : Opens (H n)}
    (hs : ∀ z ∈ Ω,z ∈ ((chartDim r).coord q).target ∧ ((chartDim r).coord q).symm z ∈ v.domain)
    (ht : IsDivisorIntegral A.manifold (chartDim r) C K (toWeil A.manifold E) T₀) :
    ReadsCurrent A.manifold (chartDim r) C K T₀ q
      (dd Ω (realLog (localFn A.manifold (chartDim r) q (valD hE v)))) := by
  rw [← zero_weil A.manifold hE] at ht
  have hc : OnChart A.manifold (chartDim r) q (zeroFamily hE) Ω (valD hE v) := by
    refine ⟨fun _ hz => (hs _ hz).1,v.domain,coefficient hE v.defines,
      fun _ hz => (hs _ hz).2,fun p => ?_,zero_associated hE v.defines⟩
    exact (section_value E hE v p).symm
  exact hc.matches _ ht

theorem reads_difference {T₁ : StrongDual ℂ (Test A.manifold (chartDim r) C K ((n-1)*2))}
    (hp : IsDivisorIntegral A.manifold (chartDim r) C K (toWeil A.manifold E) T₀)
    (hn : IsDivisorIntegral A.manifold (chartDim r) C K (toWeil A.manifold F) T₁) :
    let d := window J r q (u.toEquation eq)
    ReadsCurrent A.manifold (chartDim r) C K (T₀-T₁) q
      (normalize • (signedMetric hE hF eq hD).curvature d) := by
  let d := window J r q (u.toEquation eq)
  have hi := reads_local hE r q C K u.num (Ω:=d.domain) (fun _ hz => ⟨hz.1,hz.2.2.1⟩) hp
  have hj := reads_local hF r q C K u.den (Ω:=d.domain) (fun _ hz => ⟨hz.1,hz.2.2.2⟩) hn
  change ReadsCurrent _ _ _ _ _ _ (normalize • (signedMetric hE hF eq hD).curvature
    (inFrame eq u (baseChart r q) (baseChart_admitted r q)))
  rw [signed_difference]
  exact hi.sub hj

theorem formula_195_parts {T₁ : StrongDual ℂ (Test A.manifold (chartDim r) C K ((n-1)*2))}
    (hp : IsDivisorIntegral A.manifold (chartDim r) C K (toWeil A.manifold E) T₀)
    (hn : IsDivisorIntegral A.manifold (chartDim r) C K (toWeil A.manifold F) T₁) :
    let d := window J r q (u.toEquation eq)
    ReadsCurrent A.manifold (chartDim r) C K (T₀-T₁) q
      (curvature hD d + dd d.domain (signedLog hE hF eq hD ∘ d.e.symm)) := by
  dsimp only
  rw [← signed_decomposition]
  exact reads_difference hE hF eq hD u r q C K hp hn


end ANNS.ChapterIII.ComplexGeometry.DivisorMetric
