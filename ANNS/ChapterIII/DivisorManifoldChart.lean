module

public import ANNS.ChapterIII.DivisorSectionEquation
public import ANNS.ChapterIII.LocalDivisorOrder
public import ANNS.ChapterIII.DivisorIdeal
public import ANNS.ChapterIII.DivisorManifold

/-! # ANNS III.2.139–140. Canonical local frames in the atlas used by the integration current -/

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


include r in
theorem chartDim : A.manifold.chart.atlas.Pure n :=
  (pure_iff A.manifold.chart).mp (A.pure_iff.mpr r)

theorem compare_atlas : A.manifold.chart.atlas.Equivalent A :=
  ⟨Atlas.regular_of_morphism (reconstruction A.manifold).hom,
    Atlas.regular_of_morphism (reconstruction A.manifold).inv⟩

def baseChart : Chart X := ⟨n,(chartDim r).coord q⟩

theorem baseChart_admitted : A.Admits (baseChart r q) :=
  (Atlas.equivalent_iff.mp (compare_atlas (A:=A)) _).mp ((chartDim r).admitted q)

def window (e : Equation J) : (bundle A J).data.Display :=
  (bundle A J).data.display (baseChart r q) (baseChart_admitted r q)
    ((bundle A J).data.localFrame e)

theorem window_cover : ∃ e : Equation J,q ∈ (window J r q e).base := by
  obtain ⟨e,he⟩ := at_point J q
  exact ⟨e,(chartDim r).mem q,he⟩

theorem window_equation (e : Equation J) :
    OnChart A.manifold (chartDim r) q (zeroFamily hJ) (window J r q e).domain
      (coeff (sectionD J hJ) (window J r q e)) := by
  refine ⟨fun _ hz => hz.1,e.domain,coefficient hJ e.defines,
    fun _ hz => hz.2.2,fun p => ?_,zero_associated hJ e.defines⟩
  exact (frame_value J hJ e p).symm

theorem support (x : X) :
    ev _ x (sectionD J hJ) = 0 ↔ x ∈ Weil.support (toWeil A.manifold J) := by
  rw [zero_set,← support_weil A.manifold hJ,ideal_support]

end ANNS.ChapterIII.ComplexGeometry.DivisorMetric
