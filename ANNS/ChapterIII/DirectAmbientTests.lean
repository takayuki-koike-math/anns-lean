module

public import ANNS.ChapterIII.DirectAmbientCoordinates
public import ANNS.ChapterIII.DirectCompactStokes
public import ANNS.ChapterIII.CurveAmbientForm

/-! # ANNS III.2, (204). Compactly supported representatives of scalar forms. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3550000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical Topology
namespace ANNS.ChapterIII.ComplexGeometry.CurveMass.OnSubset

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
open Set Filter Function
open AnalyticGeometry AnalyticGeometry.Integration.Source
open AnalyticGeometry.Intersection
variable [T2Space X] [SecondCountableTopology X]
    (a : A.Pure n) (C : Centers A.manifold (chartDim a)) (K : CompactExhaustion X)
    {Z : Set A.object.space} (χ : Cutoff A.manifold (chartDim a) Z)
    (α : ChernProduct.ScalarForm A)

def ambientScalar (k : ℕ) : Source.Form A.manifold (chartDim a) C k := by
  let := (chartDim a).charted
  let := (chartDim a).real ∞
  exact assembledForm (chartDim a).coord (chartDim a).orientedCover.smooth (chartDim a).mem
    (fun q => scalarAlt k (baseChart_admitted a q) α)
    (fun q => scalarAlt_smooth _ α) (fun q x z hz =>
      scalarAlt_change (baseChart_admitted a q) (baseChart_admitted a x) α hz) C

theorem scalar_read (q : X) {z : H n} (hz : z ∈ ((chartDim a).coord q).target) :
    localForm A.manifold (chartDim a) C (ambientScalar a C α k) q z =
      scalarAlt k (baseChart_admitted a q) α z := by
  let := (chartDim a).charted
  let := (chartDim a).real ∞
  exact assembled_form_read (chartDim a).coord (chartDim a).orientedCover.smooth
    (chartDim a).mem (fun q => scalarAlt k (baseChart_admitted a q) α)
    (fun q => scalarAlt_smooth _ α) (fun q x z ht =>
      scalarAlt_change (baseChart_admitted a q) (baseChart_admitted a x) α ht) C q hz

theorem scalar_read_d (q : X) {z : H n} (hz : z ∈ ((chartDim a).coord q).target) :
    localForm A.manifold (chartDim a) C (ambientScalar a C α.exterior (k+1)) q z =
      extDeriv (localForm A.manifold (chartDim a) C (ambientScalar a C α k) q) z := by
  have he : localForm A.manifold (chartDim a) C (ambientScalar a C α k) q =ᶠ[𝓝 z]
      scalarAlt k (baseChart_admitted a q) α :=
    ((chartDim a).coord q).open_target.eventually_mem hz |>.mono fun _ hy =>
      scalar_read a C α q hy
  rw [scalar_read a C _ q hz,he.extDeriv_eq]
  exact (scalarAlt_d _ α hz).symm

def scalarTest (k : ℕ) : Source.Test A.manifold (chartDim a) C K k :=
  Cut A.manifold (chartDim a) C K χ (ambientScalar a C α k)

theorem scalarTest_read {q : X} (hq : q ∈ Z) :
    localForm A.manifold (chartDim a) C (scalarTest a C K χ α k).val q
      ((chartDim a).coord q q) = scalarAlt k (baseChart_admitted a q) α ((chartDim a).coord q q) :=
  (RegularIntegration.cut_coord_near A.manifold (chartDim a) C K χ
    (ambientScalar a C α k) hq).eq_of_nhds.trans
    (scalar_read a C α q (((chartDim a).coord q).map_source ((chartDim a).mem q)))

end ANNS.ChapterIII.ComplexGeometry.CurveMass.OnSubset
