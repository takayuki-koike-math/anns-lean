module

public import ANNS.ChapterIII.DivisorEffectiveCurrent
public import ANNS.ChapterIII.SmoothMetricExists
public import ANNS.ChapterIII.SingularMetricEquality

/-! # ANNS III.2.139–140. The metric of III.2.140 for every effective divisor, with intrinsic almost-everywhere class -/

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


theorem reference_independent (k : (bundle A J).data.Metric) :
    (singular J hJ hD).Equivalent (singular J hJ k) :=
  independent _ hD (nondegenerate_section J hJ) k

theorem normalized_off (x : X) (hx : x ∉ Weil.support (toWeil A.manifold J)) (ξ η : ℂ) :
    (singular J hJ hD).form x (ξ • ev _ x (sectionD J hJ)) (η • ev _ x (sectionD J hJ)) =
      ξ * conj η :=
  off_divisor _ hD (nondegenerate_section J hJ) (mt (support J hJ x).mp hx) _ _

theorem example_2_140 :
    ∃ k : (bundle A J).data.SingularMetric, k.Semipositive ∧
      (∀ x ∉ Weil.support (toWeil A.manifold J),∀ ξ η : ℂ,
        k.form x (ξ • ev _ x (sectionD J hJ)) (η • ev _ x (sectionD J hJ)) = ξ * conj η) ∧
      (∀ d : (bundle A J).data.Display,
        k.weight d ∘ d.e.symm =ᵐ[volume.restrict (d.domain : Set _)]
          realLog (equation (sectionD J hJ) d)) ∧
      ∀ U : StrongDual ℂ (Test A.manifold (chartDim r) C K ((n-1)*2)),
        IsDivisorIntegral A.manifold (chartDim r) C K (toWeil A.manifold J) U →
        ∀ y : X, ∃ e : Equation J,y ∈ (window J r y e).base ∧
          ReadsCurrent A.manifold (chartDim r) C K U y
            (normalize • k.curvature (window J r y e)) := by
  let t := (bundle A J).data.metric_exists_countable.some
  refine ⟨singular J hJ t,positive J hJ t,normalized_off J hJ t,
    fun d => weight_ae _ t d (nondegenerate_section J hJ),fun U hu y => ?_⟩
  obtain ⟨e,hy⟩ := window_cover J r y
  exact ⟨e,hy,reads_singular J hJ r y C K t e hu⟩

theorem effective_of_weil (D : Weil.Divisor A.object) (hd : Weil.Effective D) :
    Effective (ofWeil A.manifold D) :=
  (effective_compare _ _).mpr (by rw [toWeil_ofWeil];exact hd)

end ANNS.ChapterIII.ComplexGeometry.DivisorMetric
