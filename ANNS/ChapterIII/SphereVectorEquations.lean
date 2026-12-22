module

public import ANNS.ChapterIII.SphereVectorOrder
public import ANNS.ChapterIII.LineSectionClass

/-! # ANNS v1.2 p.517, III.2.178. The local equations (197) of the actual tangent section -/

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

open CategoryTheory AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed
open ANNS.ChapterII.SheafModules
open Descent
open Descent.Frame (sec resM)
open AnalyticGeometry.CurveIndex AnalyticGeometry.LocalEquation
open QuotientCoherence (germAt)

abbrev charts (i : Fin 2) : Opens X := region (coordinate e i)

theorem cover : iSup (charts e) = ⊤ := by
  apply top_unique
  intro y _
  apply Opens.mem_iSup.mpr
  by_cases h : y = infinity e
  · subst y
    exact ⟨1,infinity_mem e⟩
  exact ⟨0,(finite_iff e).mpr h⟩

def frameChart (i : Fin 2) : RankDescent.Triv (Tangent.bundle b).sheaf (charts e i) 1 where
  coord := (frameAt b e i).coord
  res h k a j := (frameAt b e i).basisChart.chart.res h k a j

def frames : Descent.Framing (Tangent.bundle b).sheaf where
  I := Fin 2
  family := charts e
  total := cover e
  frame i := (frameChart b e i).lineFrame

def sheafSection : sec (Tangent.bundle b).sheaf ⊤ :=
  ((Tangent.bundle b).data.fromSheaf ⊤).symm (field b e)

theorem sheafSection_ne : sheafSection b e ≠ 0 := by
  intro h
  apply field_ne b e
  rw [← ((Tangent.bundle b).data.fromSheaf ⊤).apply_symm_apply (field b e)]
  rw [show ((Tangent.bundle b).data.fromSheaf ⊤).symm (field b e) = 0 from h,map_zero]

abbrev entry (i : Fin 2) :=
  Section.localValue (R:=A.object) (frames b e) (sheafSection b e) i

theorem entry_value (i : Fin 2) (y : charts e i) :
    A.object.value y (entry b e i) =
      evalFrame (Tangent.bundle b) (frameAt b e i) y.val (field b e) := by
  refine (Atlas.value (A:=A) (entry b e i) y).trans ?_
  refine (read_point (Tangent.bundle b) (frameAt b e i) (sheafSection b e) y).trans ?_
  rw [← eval_section (Tangent.bundle b) (frameAt b e i) (sheafSection b e) y.val,
    sheafSection,AddEquiv.apply_symm_apply]

theorem trivial_first : entry b e 0 = 1 := by
  apply Subtype.ext
  funext y
  exact ((Atlas.value (A:=A) (entry b e 0) y).symm.trans (entry_value b e 0 y)).trans
    (affine_value b e y.property)

def w : Sections A.object.space (charts e 1) :=
  A.ofGood (charts e 1) (scalarCoord e 1) (fun _ hx ↦ good_scalar e 1 hx)

theorem minus_square : entry b e 1 = -(w e)^2 := by
  apply Subtype.ext
  funext y
  exact ((Atlas.value (A:=A) (entry b e 1) y).symm.trans (entry_value b e 1 y)).trans
    (second_value b e y.property)

end ANNS.ChapterIII.ComplexGeometry.SphereDifferential
