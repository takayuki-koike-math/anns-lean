module

public import ANNS.ChapterIII.TangentCoordinateVector

/-! # ANNS v1.2 p.517, III.2.178. Tangent frames for arbitrary admitted coordinates on the original curve -/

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


variable (hc : A.Admits ⟨1,c⟩) (hd : A.Admits ⟨1,d⟩)

def vectorFrame : (Tangent.bundle b).data.Frame (region c) where
  basis := basis b hc
  sections j := by
    rw [Subsingleton.elim j 0]
    apply ((Tangent.bundle b).data.section_iff _).mpr
    intro y hy
    have h := jac_good hc (b.admitted y) hy (b.mem y)
    have ht := (Tangent.bundle b).data.good_write (i:=y) (b.mem y)
      (h.smul (good_const (Pi.single (0:Fin 1) (1:ℂ))))
    apply Atlas.RegularAt.congr ht
    filter_upwards [c.open_source.eventually_mem hy,
      (b.coord y).open_source.eventually_mem (b.mem y)] with z hz hi
    change z ∈ region c at hz
    rw [Presentation.extend,dite_eq_left hz,basis_value b hc hz hi,map_smul]
    rw [← Metric.native_column (L:=(Tangent.bundle b).data) y hi]
    rfl

def partialDisplay : (Tangent.bundle b).data.Display :=
  (Tangent.bundle b).data.display ⟨1,c⟩ hc (vectorFrame b hc)

abbrev partialVector (y : X) := (partialDisplay b hc).basisVector y 0

theorem partial_value (hx : x ∈ c.source) {i : X} (hi : x ∈ (b.coord i).source) :
    partialVector b hc x = jac c (b.coord i) x • (partialAt b i).basisVector x 0 := by
  rw [partialVector,Display.basisVector,(partialDisplay b hc).frame.column hx]
  exact basis_value b hc hx hi

theorem transform (hx : x ∈ c.source) (hy : x ∈ d.source) :
    partialVector b hc x = jac c d x • partialVector b hd x := by
  rw [partial_value b hc hx (b.mem x),partial_value b hd hy (b.mem x),smul_smul,
    mul_comm,← jac_comp hc hd (b.admitted x) hx hy (b.mem x)]

theorem partial_nonzero (hx : x ∈ c.source) : partialVector b hc x ≠ 0 := by
  rw [partialVector,Display.basisVector,(partialDisplay b hc).frame.column hx]
  exact Module.Basis.ne_zero _ _

theorem coefficient (hx : x ∈ c.source) (hy : x ∈ d.source) :
    (partialDisplay b hd).coefficient (partialDisplay b hc) 0 0 x = jac c d x := by
  change (vectorFrame b hd).read x (partialVector b hc x) 0 = _
  rw [transform b hc hd hx hy,map_smul,Pi.smul_apply]
  change _ • ((vectorFrame b hd).read x ((vectorFrame b hd).write x (Pi.single 0 1))) 0 = _
  rw [(vectorFrame b hd).read_write hy,Pi.single_eq_same,smul_eq_mul,mul_one]

end ANNS.ChapterIII.ComplexGeometry.SphereDifferential
