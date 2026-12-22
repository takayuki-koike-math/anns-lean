module

public import ANNS.ChapterIII.TangentCoordinateFrame
public import ANNS.ChapterIII.ReciprocalTangent
public import ANNS.ChapterIII.ProjectivePointWeil

/-! # ANNS v1.2 p.517, III.2.178. The reciprocal charts at zero and infinity -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6400
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 260000

open Set Filter
open scoped Topology Classical ComplexConjugate
namespace ANNS.ChapterIII.ComplexGeometry.SphereDifferential

open TopologicalSpace Atlas HolBundle HolBundle.Presentation
open ComplexTangent Tangent Bidegree Bidegree.WithFrame Bidegree.WithFrame.Connection
open scoped ContDiff ComplexOrder

open CanonicalCoordinates KodairaEmbedding
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {A : Atlas X} {B : Atlas Y}
    (b : A.Pure 1) {x : X} {c d : OpenPartialHomeomorph X (H 1)}


open ANNS.Projective ProjectiveAtlas ProjectiveMetric
open AnalyticGeometry
open EllipticDifferential (through through_admits through_source through_jac)

variable (e : A.Biholo (standard 1))

abbrev coordinate (i : Fin 2) := through e (patch i)

theorem admitted (i : Fin 2) : A.Admits ⟨1,coordinate e i⟩ :=
  through_admits e (standard_chart i)

def scalarCoord (i : Fin 2) (y : X) : ℂ := coordinate e i y 0

theorem good_scalar (i : Fin 2) (hx : x ∈ (coordinate e i).source) :
    A.Good (scalarCoord e i) x :=
  (good_pi.mp (good_chart (admitted e i) hx)) 0

abbrev infinity : X := e.e.symm PointOnLine.p

theorem finite_iff : x ∈ (coordinate e 0).source ↔ x ≠ infinity e := by
  refine (through_source e _ _).trans (PointOnLine.in_chart.trans ?_)
  exact not_congr e.e.eq_symm_apply.symm

theorem infinity_mem : infinity e ∈ (coordinate e 1).source := by
  rw [through_source,infinity,e.e.apply_symm_apply]
  exact PointOnLine.hp

theorem coord_zero_iff (hx : x ∈ (coordinate e 1).source) :
    scalarCoord e 1 x = 0 ↔ x = infinity e :=
  (PointOnLine.zero_iff ⟨e.e x,hx.2⟩).trans e.e.eq_symm_apply.symm

theorem jac_patches {i j : Fin 2} (hij : i ≠ j)
    (hi : x ∈ (coordinate e i).source) (hj : x ∈ (coordinate e j).source) :
    jac (coordinate e i) (coordinate e j) x = -(scalarCoord e j x)^2 := by
  rw [through_jac,jac,Matrix.det_fin_one,Jacobian.hol_apply,reciprocal _ _ hij]
  change fderiv ℂ recip (patch i (e.e x)) (Pi.single 0 1) 0 = -(patch j (e.e x) 0)^2
  rw [recip_derivative (overlap_ne (x:=e.e x) hij hi.2 hj.2),← inv_pow,← overlap_coord (x:=e.e x) hij hi.2]

/-- The two coordinate vector fields on X, before extending across infinity. -/
abbrev D (i : Fin 2) (y : X) := partialVector b (admitted e i) y

theorem at_overlap (h0 : x ∈ (coordinate e 0).source) (h1 : x ∈ (coordinate e 1).source) :
    D b e 0 x = (-(scalarCoord e 1 x)^2) • D b e 1 x := by
  rw [D,transform b (admitted e 0) (admitted e 1) h0 h1,
    jac_patches e (by decide) h0 h1]

end ANNS.ChapterIII.ComplexGeometry.SphereDifferential
