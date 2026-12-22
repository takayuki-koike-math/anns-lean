module

public import ANNS.ChapterIII.WeierstrassSectionValues
public import ANNS.ChapterIII.CurveHighDegree
public import ANNS.ChapterIII.CurveCurvatureMass

/-! # ANNS v1.2 p.516. Completeness of the linear system and the curvature integral -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6400
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 260000

open CategoryTheory TopologicalSpace Opposite Set Filter
open scoped Topology Classical
namespace ANNS.ChapterIII.ComplexGeometry.WeierstrassPlane

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent
open ANNS.Projective HolBundle ProjectiveAtlas ProjectiveMetric ProjectiveMetric.QuotientLine
open AnalyticGeometry AnalyticGeometry.CurveIndex
open QuotientCoherence (germAt)
open scoped PeriodPair LinearAlgebra.Projectivization

variable (L : PeriodPair)


attribute [local instance] compactTorus connectedTorus hausdorffTorus
open LocalEquation Fractions Principal Along
open scoped nonZeroDivisors

open KodairaEmbedding

theorem section_dimension :
    Module.finrank ℂ (Global (tripleLine L)) = 3 := by
  have hc : canonicalClass (curvePure L) = 0 := FiberExpansion.Elliptic.curveCanonical _
  have hg : genus (torusAtlas L) = 1 := by
    rw [← hZero_canonical (curvePure L),hc,hZero_trivial (curvePure L)]
  have hd := triple_degree L
  have hs := linear_system (curvePure L) (Line.cl (tripleLine L)) (by rw [hd,hg]; norm_num)
  have hh : hZero (surface L) (Line.cl (tripleLine L)) =
      Module.finrank ℂ (Global (tripleLine L)) :=
    (hZero_group (A:=torusAtlas L) (tripleLine L).rank).trans (hzero (tripleLine L)).finrank_eq
  rw [hd,hg,hh] at hs
  omega

theorem section_bijective : Function.Bijective (tripleSystem L) := by
  let _ := finite_global (tripleLine L)
  have hd : Module.finrank ℂ (H 3) = Module.finrank ℂ (Global (tripleLine L)) := by
    rw [section_dimension]
    simp [H]
  exact ⟨section_injective L,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mp (section_injective L)⟩

/-- Thus 1, ℘ and ℘′ form the complete linear system, in this order. -/
def fullSystem : H 3 ≃ₗ[ℂ] Global (tripleLine L) :=
  LinearEquiv.ofBijective (tripleSystem L) (section_bijective L)

theorem fullSystem_realizes :
    Realizes (fullSystem L).toLinearMap (parametrization L) := realizes_triple L

open HolBundle.Presentation HolBundle.Presentation.Hodge
open Dolbeault.ScalarForms Dolbeault.ScalarForms.Smooth
open MeasureTheory

variable [MeasurableSpace (Torus L)] [BorelSpace (Torus L)]
    (G : Fundamental.Metric (curvePure L))

theorem integral_hyperplane (g : (hyperplane L).data.Metric) :
    Hodge.integral G (ChernProduct.curvature g) = (3 : ℂ) := by
  rw [CurveMass.integral_degree G (hyperplane L),degree_three]
  norm_num

theorem integral_restrictedFS :
    Hodge.integral G (ChernProduct.curvature (restrictedFS L)) = (3 : ℂ) :=
  integral_hyperplane L G _

end ANNS.ChapterIII.ComplexGeometry.WeierstrassPlane
