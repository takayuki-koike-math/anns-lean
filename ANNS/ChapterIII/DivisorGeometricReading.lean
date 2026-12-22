module

public import ANNS.ChapterIII.DivisorGeometricWeights

/-! # ANNS III.2.139, (195), (201). Pointwise readings on the two presentations -/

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

abbrev placed (P : Presentation A V 1) (v : (line A).RealForms ⊤ k) :=
  inFrames P ((line A).asBase v)


theorem placed_at {y : X} (hy : y ∈ (adaptedWindow D b x u).base) :
    let d := adaptedWindow D b x u
    evaluate d.domain (d.e y) (Pairing.read d (placed (divisorBundle D).data v)) =
      coeff (baseChart_admitted b x) v (d.e y) := by
  let d := adaptedWindow D b x u
  let a := full (baseChart_admitted b x)
  have hx : y ∈ a.base := d.source hy
  refine (real_read v (sameChart d) le_top hy).symm.trans ?_
  refine Eq.trans ?_ (coeff_at (baseChart_admitted b x) v hx).symm
  have hl := realAt_coords v ((sameChart d).cut a.base) (sameChart d)
    ((sameChart d).cut_le _) (x:=y) ⟨hy,hx⟩ trivial
  change _ = Bidegree.back (Jacobian.hol (a.coords a) (a.e y)) (realAt v (sameChart d) y) at hl
  rw [a.coords_self hx,back_one] at hl
  have hr := realAt_coords v ((sameChart d).cut a.base) a
    ((sameChart d).cut_in _) (x:=y) ⟨hy,hx⟩ trivial
  change _ = Bidegree.back (Jacobian.hol (a.coords a) (a.e y)) _ at hr
  rw [a.coords_self hx,back_one] at hr
  exact hl.symm.trans hr

open ANNS.ManifoldSimplexCurrents ANNS.ChartScalarReconstruction ANNS.ManifoldExteriorDerivative
theorem field_of_point (C : Centers A.manifold (chartDim b))
    {f g : Source.Form A.manifold (chartDim b) C k}
    (he : atPoint A.manifold (chartDim b) C f x = atPoint A.manifold (chartDim b) C g x) :
    field A.manifold (chartDim b) C f x = field A.manifold (chartDim b) C g x := by
  let h := A.manifold
  let a := chartDim b
  let := h.hausdorff
  let := a.charted
  let := a.real ∞
  let c := a.coord x
  have hc := a.orientedCover.smooth x
  change scalarForm C f x = scalarForm C g x
  rw [← section_coordinate c hc (scalarForm C f) (a.mem x),
      ← section_coordinate c hc (scalarForm C g) (a.mem x)]
  exact congrArg (fun t : Frame.Alt n k => t.compContinuousLinearMap
    (mfderiv 𝓘(ℝ,H n) 𝓘(ℝ,H n) c x)) he


end ANNS.ChapterIII.ComplexGeometry.CurveMass