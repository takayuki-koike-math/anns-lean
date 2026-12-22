module

public import ANNS.ChapterIII.DivisorGeometricReading

/-! # ANNS III.2.139, (195), (201). Weighted coefficients in a divisor chart -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 220000

open Set Filter Function
open scoped Topology Classical
namespace ANNS.ChapterIII.ComplexGeometry.CurveMass

open TopologicalSpace ComplexTangent MeasureTheory
open Bidegree Bidegree.WithFrame Bidegree.WithFrame.Connection
open LocalDolbeault Plurisubharmonic.PotentialCurrent Bidegree.Transport
open scoped TensorProduct ContDiff ComplexConjugate
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5200
variable {n m k p q : ℕ} {Ω U : Opens (H n)} {W : Opens (H m)}
    {F : H n → H m} {G : H m → H n}

open Bundle HolBundle HolBundle.Presentation
open scoped Bundle
open CategoryTheory
open Dolbeault.ScalarForms Dolbeault.ScalarForms.Smooth.Flatness
open CurrentDR CurrentDR.Pairing
open scoped Manifold
variable {X : Type} [TopologicalSpace X] {A : Atlas X}
    {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    [TopologicalSpace (TotalSpace (H 1) V)] {P : Presentation A V 1}

open ChernProduct Hodge Plurisubharmonic.Representation
open AnalyticGeometry.Integration AnalyticGeometry.Integration.Lelong
open DivisorMetric

open AnalyticGeometry AnalyticGeometry.Integration.DivisorCurrent Source
open ANNS.ChapterII ANNS.ChapterII.Ringed
attribute [local instance] OrderedCech.has_ext
variable [T2Space X] [SecondCountableTopology X]
    (D : Weil.Divisor A.object) (b : A.Pure n)

open Siu.Localized
variable (x : X) (u : DivisorMetric.Adapted D)
    (v : (line A).RealForms ⊤ k)

abbrev adaptedTest {f : X → ℂ} (hf : (divisorBundle D).data.SmoothOn ⊤ f) :=
  let d := adaptedWindow D b x u
  retractTest d.domain
    (Pairing.read d (Hodge.scale (placed (divisorBundle D).data v) hf))

variable {f : X → ℂ} (hf : (divisorBundle D).data.SmoothOn ⊤ f)
    {J : Set X} (hj : IsCompact J) (hi : J ⊆ (adaptedWindow D b x u).base)
    (hs : ∀ y ∉ J,f y = 0)

include hj hi hs in
theorem weighted_chart {y : X} (hy : y ∈ ((chartDim b).coord x).source) :
    realTest k ((chartDim b).coord x y) (adaptedTest D b x u v hf) =
      f y • alt (baseChart_admitted b x) v ((chartDim b).coord x y) := by
  let d := adaptedWindow D b x u
  let η := adaptedTest D b x u v hf
  change Frame.realize k (Frame.ev (d.e y) η) = _
  by_cases h : y ∈ d.base
  · have he : includeForm d.domain η =
        Pairing.read d (Hodge.scale (placed (divisorBundle D).data v) hf) :=
      carried_test d (scale_carried _ hf hs) hj hi
    rw [← Frame.include_ev,he]
    have e := Hodge.scale_apply (placed (divisorBundle D).data v) hf ⟨d,le_top⟩ (d.to_domain h)
    change evaluate d.domain (d.e y) _ = f (d.e.symm (d.e y)) •
      evaluate d.domain (d.e y) (Pairing.read d (placed (divisorBundle D).data v)) at e
    rw [d.e.left_inv hy,placed_at D b x u v h] at e
    exact (congrArg (Frame.realize k) e).trans (map_smul _ _ _)
  have ho : d.e y ∉ d.domain := fun h' =>
    h (by simpa only [d.e.left_inv hy] using d.from_domain h')
  rw [Frame.ev_zero η ho,map_zero,hs _ (mt (@hi y) h)]
  apply ContinuousAlternatingMap.ext
  intro w
  exact (zero_mul _).symm


end ANNS.ChapterIII.ComplexGeometry.CurveMass