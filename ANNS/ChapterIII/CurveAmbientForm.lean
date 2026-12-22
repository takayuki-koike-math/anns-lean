module

public import ANNS.ChapterIII.CurveRealAssembly
public import ANNS.ChapterIII.IntersectionTrace

/-! # ANNS III.2.142, (198)–(199). Genuine smooth differential forms in the current test model of III.2.97 -/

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

open AnalyticGeometry.Integration.Source
variable [T2Space X] [SecondCountableTopology X]
    (a : A.Pure n) (C : Centers A.manifold (chartDim a))
    (v : (line A).RealForms ⊤ k)

def ambientForm : Source.Form A.manifold (chartDim a) C k := by
  let := (chartDim a).charted
  let := (chartDim a).real ∞
  exact assembledForm (chartDim a).coord (chartDim a).orientedCover.smooth (chartDim a).mem
    (fun q => alt (baseChart_admitted a q) v)
    (fun q => alt_smooth _ v) (fun q x z hz =>
      alt_change (baseChart_admitted a q) (baseChart_admitted a x) v hz) C

theorem ambient_read (q : X) {z : H n} (hz : z ∈ ((chartDim a).coord q).target) :
    localForm A.manifold (chartDim a) C (ambientForm a C v) q z =
      alt (baseChart_admitted a q) v z := by
  let := (chartDim a).charted
  let := (chartDim a).real ∞
  exact assembled_form_read (chartDim a).coord (chartDim a).orientedCover.smooth
    (chartDim a).mem (fun q => alt (baseChart_admitted a q) v)
    (fun q => alt_smooth _ v) (fun q x z ht =>
      alt_change (baseChart_admitted a q) (baseChart_admitted a x) v ht) C q hz

def curvatureForm (L : HolBundle.Object A 1) (g : L.data.Metric) :=
  ambientForm a C (ChernProduct.cycle ⟨L,g⟩).val


end ANNS.ChapterIII.ComplexGeometry.CurveMass