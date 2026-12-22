module

public import ANNS.ChapterIII.EllipticBiholoFrame
public import ANNS.ChapterIII.TangentCoordinateFrames

/-! # ANNS v1.2 p.517, III.2.178. Transformation of the tangent basis on a complex curve -/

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


def partialAt (i : X) : (Tangent.bundle b).data.Display :=
  (Tangent.bundle b).data.display ⟨1,b.coord i⟩ (b.admitted i)
    ((Tangent.bundle b).data.localFrame i)

theorem partial_base {i : X} : x ∈ (partialAt b i).base ↔ x ∈ (b.coord i).source :=
  ⟨fun h ↦ h.1,fun h ↦ ⟨h,h⟩⟩

theorem partial_change {i j : X} (hi : x ∈ (b.coord i).source)
    (hj : x ∈ (b.coord j).source) :
    (partialAt b i).coefficient (partialAt b j) 0 0 x = jac (b.coord j) (b.coord i) x := by
  refine (Metric.native_coeff (L:=(Tangent.bundle b).data) i j hi hj).trans ?_
  rw [Tangent.velocity_matrix b j i hj hi,jac,Matrix.det_fin_one]
  rfl

variable (hc : A.Admits ⟨1,c⟩)

/-- In the coordinate c this is the basis vector ∂/∂c. -/
def basis (y : region c) : Module.Basis (Fin 1) ℂ ((Tangent.bundle b).V y.val) :=
  (((Tangent.bundle b).data.localFrame y.val).basis ⟨y.val,b.mem y.val⟩).unitsSMul
    (fun _ ↦ Units.mk0 (jac c (b.coord y.val) y.val)
      (jac_ne hc (b.admitted y.val) y.property (b.mem y.val)))

theorem basis_value {i : X} (hx : x ∈ c.source) (hi : x ∈ (b.coord i).source) :
    basis b hc ⟨x,hx⟩ 0 = jac c (b.coord i) x • (partialAt b i).basisVector x 0 := by
  let f := partialAt b x
  have hv : basis b hc ⟨x,hx⟩ 0 = jac c (b.coord x) x • f.basisVector x 0 := by
    rw [basis,Module.Basis.unitsSMul_apply,Display.basisVector,
      f.frame.column (show x ∈ _ from b.mem x)]
    rfl
  let k := partialAt b i
  have he : f.basisVector x 0 = k.coefficient f 0 0 x • k.basisVector x 0 :=
    Metric.frame_span k ((partial_base b).mpr hi) _
  have ht : k.coefficient f 0 0 x = jac (b.coord x) (b.coord i) x :=
    partial_change b hi (b.mem x)
  rw [hv,he,ht,smul_smul,mul_comm,← jac_comp hc (b.admitted x) (b.admitted i) hx (b.mem x) hi]

end ANNS.ChapterIII.ComplexGeometry.SphereDifferential
