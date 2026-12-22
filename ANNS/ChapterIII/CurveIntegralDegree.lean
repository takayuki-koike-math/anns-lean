module

public import ANNS.ChapterIII.ProjectiveDivisorCount
public import ANNS.ChapterIII.ProjectiveLineClassification
public import ANNS.ChapterIII.CurvePeriodAgreement

/-! # ANNS III.2.141. Degree by the actual curvature integral, without auxiliary triangles -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 220000

open Set Filter Function
open scoped Topology Classical
namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Picard.Curve

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent
open OrderedCech OrderedCech.Comparison OrderedCech.TopologicalComparison
attribute [local instance] OrderedCech.has_ext
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5400
open HolBundle HolBundle.Presentation HolBundle.Presentation.Hodge
open HolBundle.Presentation.Dolbeault
open Picard.Torus (complexOnO realOnO towerOnO)
attribute [local instance] complexOnO realOnO towerOnO
variable {X : Type} [TopologicalSpace X] [T2Space X] {A : Atlas X}

open CurveIndex LineDegree Principal
attribute [local instance] CurveIndex.carrierCompact

open DivisorMetric CurveMass MeasureTheory

variable [CompactSpace X] [SecondCountableTopology X] [ConnectedSpace X] (b : A.Pure 1)

def IntegralDegree (δ : Classes A.object →+ ℤ) :=
  ∀ [MeasurableSpace X] [BorelSpace X],∀ (G : Fundamental.Metric b)
    (L : HolBundle.Object A 1) (g : L.data.Metric),
    Hodge.integral G (L.data.asBase (g.chernReal ⊤)) = (δ (Line.cl L) : ℂ)

theorem integralDegree : IntegralDegree b (algebraicDegree b) :=
  fun G L g => integral_chern G L g

theorem IntegralDegree.eq {δ : Classes A.object →+ ℤ} (hδ : IntegralDegree b δ) :
    δ = algebraicDegree b := by
  let _ : MeasurableSpace X := borel _
  let _ : BorelSpace X := ⟨rfl⟩
  let G := Tangent.Hermitian.choose b
  apply AddMonoidHom.ext
  intro u
  obtain ⟨D,rfl⟩ := onto_divisors b u
  have e : lineOf A.manifold D = Line.cl (divisorBundle D) := lineOf_bundle A D
  rw [e]
  let g := (divisorBundle D).data.metric_exists.some
  exact Int.cast_injective (α:=ℂ) ((hδ G _ g).symm.trans (integral_chern G _ g))

theorem proposition_2_141_integral :
    ∃! δ : Classes A.object →+ ℤ,IntegralDegree b δ ∧ Function.Surjective δ :=
  ⟨algebraicDegree b,⟨integralDegree b,CurveIndex.surjective b⟩,
    by rintro _ ⟨h,_⟩; apply IntegralDegree.eq b; exact @h⟩

theorem integral_onto [MeasurableSpace X] [BorelSpace X] (G : Fundamental.Metric b)
    (m : ℤ) :
    ∃ L : HolBundle.Object A 1,∀ g : L.data.Metric,
      Hodge.integral G (L.data.asBase (g.chernReal ⊤)) = (m:ℂ) := by
  obtain ⟨u,rfl⟩ := CurveIndex.surjective b m
  obtain ⟨D,rfl⟩ := onto_divisors b u
  refine ⟨divisorBundle D,fun g => ?_⟩
  rw [integral_chern G]
  exact congrArg (fun w => (algebraicDegree b w : ℂ)) (lineOf_bundle A D).symm

local instance : ConnectedSpace (Projectivization ℂ (ComplexTangent.H (1+1))) := ProjectiveAtlas.standard_connected 1
local instance : SecondCountableTopology (Projectivization ℂ (ComplexTangent.H (1+1))) :=
  ProjectiveAtlas.countable (E:=H (1+1))


theorem projective_integral_degree :
    Function.Bijective (algebraicDegree (ProjectiveMetric.pureStd 1)) ∧
      ∀ L : BundleOnLine,∀ m : ℤ,algebraicDegree (ProjectiveMetric.pureStd 1) (Line.cl L) = m ↔
        HolBundle.Isomorphic L (twisting m) := by
  have h : (⇑(algebraicDegree (ProjectiveMetric.pureStd 1))) = ⇑projectiveDegree :=
    funext fun x => (projective_comparison x).symm
  rw [h]
  exact ⟨projectiveDegree.bijective,degree_iff⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Picard.Curve
