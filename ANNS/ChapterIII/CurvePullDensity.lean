module

public import ANNS.ChapterIII.CurveAmbientForm
public import ANNS.ChapterIII.PairedEvaluation
public import ANNS.ChapterIII.IntersectionRegularMap
public import ANNS.ChapterIII.PairedLebesgue

/-! # ANNS III.2.142, (198)–(199). Density of the pulled form in paired real coordinates -/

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
variable {X : TopCat.{0}} {A : Atlas X}
    {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    [TopologicalSpace (TotalSpace (H 1) V)] {P : Presentation A V 1}

open ChernProduct Hodge Plurisubharmonic.Representation
open AnalyticGeometry.Integration AnalyticGeometry.Integration.Lelong
open DivisorMetric

open AnalyticGeometry Integration.Source Integration.Restriction Atlas.Paired
open ANNS.ChapterII ANNS.ChapterII.Ringed
attribute [local instance] OrderedCech.has_ext

variable [T2Space X] [SecondCountableTopology X]
    (a : A.Pure n) (C : Centers A.manifold (chartDim a))
    {Z : Set A.object.space} (s : Source A.object Z) (b : s.smooth.chart.atlas.Pure p)
    (v : (line A).RealForms ⊤ (p*2))

abbrev projected : s.domain.space.toTopCat ⟶ X := (Intersection.toSurface s).val.base

omit [T2Space X] [SecondCountableTopology X] in
theorem projected_eq (y : s.domain.space) : projected s y = s.project y := rfl

omit [T2Space X] [SecondCountableTopology X] in
theorem regular : s.smooth.chart.atlas.Regular A (projected s) :=
  Atlas.regular_of_morphism (A:=s.smooth.chart.atlas) (B:=A) (Intersection.toSurface s)

def pulled (v : (line A).RealForms ⊤ k) : (line s.smooth.chart.atlas).RealForms ⊤ k :=
  (line A).pullReal (F:=projected s) (line s.smooth.chart.atlas) (regular s) ⊤ k v

theorem pulled_coeff (y : s.domain.space) (q : X) {z : H p} (hz : z ∈ (b.coord y).target)
    (hq : s.project ((b.coord y).symm z) ∈ ((chartDim a).coord q).source) :
    coeff (b.admitted y) (pulled s v) z =
    Bidegree.back (Jacobian.hol (s.viewC A.manifold (chartDim a) b y q) z)
      (coeff (baseChart_admitted a q) v (s.viewC A.manifold (chartDim a) b y q z)) := by
  let t := (b.coord y).symm z
  have hr := pullReal_at (F:=projected s) (line A) (line s.smooth.chart.atlas) (regular s)
    v (full (b.admitted y)) (full (baseChart_admitted a q)) (y:=t)
    ((b.coord y).map_target hz) hq (show projected s t ∈ (⊤ : Opens X) from trivial)
  rw [← coeff_at (b.admitted y) _ ((b.coord y).map_target hz),
    ← coeff_at (x:=projected s t) (baseChart_admitted a q) v hq] at hr
  change coeff (b.admitted y) (pulled s v) ((b.coord y) ((b.coord y).symm z)) =
    Bidegree.back (Jacobian.hol (s.viewC A.manifold (chartDim a) b y q)
      ((b.coord y) ((b.coord y).symm z))) _ at hr
  rw [(b.coord y).right_inv hz] at hr
  exact hr

theorem density_pull (y : s.domain.space) {z : Model p} (hz : z ∈ (coord b y).target) :
    s.density A.manifold (chartDim a) b C (ambientForm a C v) y z =
      2^p * Bidegree.density p (coeff (b.admitted y) (pulled s v) (Atlas.Paired.join p z)) := by
  let q := s.project ((coord b y).symm z)
  have hq := (chartDim a).mem q
  rw [s.density_complex A.manifold (chartDim a) b C y q (ambientForm a C v) hz hq,
    ambient_read a C v q (z:=s.view A.manifold (chartDim a) b y q z)
      ((chartDim a).coord q |>.map_source hq),
    pulled_coeff a s b v y q (z:=Atlas.Paired.join p z) hz.2 hq,alt]
  exact Bidegree.Frame.complex_density
    (fderiv ℂ (s.viewC A.manifold (chartDim a) b y q) (Atlas.Paired.join p z)) _


end ANNS.ChapterIII.ComplexGeometry.CurveMass