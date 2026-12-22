module

public import ANNS.ChapterIII.CanonicalCoordinateJacobian

/-! # ANNS v1.2 p.516. Canonical sections in arbitrary admitted coordinates -/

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
namespace ANNS.ChapterIII.ComplexGeometry.CanonicalCoordinates

open TopologicalSpace Atlas HolBundle HolBundle.Presentation
open ComplexTangent Tangent Bidegree Bidegree.WithFrame Bidegree.WithFrame.Connection
open scoped ContDiff ComplexOrder

variable {X : Type} [TopologicalSpace X] {A B : Atlas X}
    {c d e : OpenPartialHomeomorph X (H 1)} {x : X}


variable (a : A.Pure 1) (hc : A.Admits ⟨1,c⟩)

def region (c : OpenPartialHomeomorph X (H 1)) : Opens X := ⟨c.source,c.open_source⟩

/-- Use the coordinate at x first and rewrite the result in every native
chart before proving holomorphicity. -/
def blade (y : region c) : Module.Basis (Fin 1) ℂ ((canonical a).V y.val) :=
  (((canonical a).data.localFrame y.val).basis ⟨y.val,a.mem y.val⟩).unitsSMul
    (fun _ ↦ Units.mk0 (jac (a.coord y.val) c y.val)
      (jac_ne (a.admitted y.val) hc (a.mem y.val) y.property))

theorem blade_value {i : X} (hx : x ∈ c.source) (hi : x ∈ (a.coord i).source) :
    blade a hc ⟨x,hx⟩ 0 = jac (a.coord i) c x • (PoincareDescent.dz a i).basisVector x 0 := by
  let f := PoincareDescent.dz a x
  have hv : blade a hc ⟨x,hx⟩ 0 = jac (a.coord x) c x • f.basisVector x 0 := by
    rw [blade,Module.Basis.unitsSMul_apply,Display.basisVector,
      f.frame.column (show x ∈ _ from a.mem x)]
    rfl
  let k := PoincareDescent.dz a i
  have hi' := (PoincareDescent.dz_base a i _).mpr hi
  have he : f.basisVector x 0 = k.coefficient f 0 0 x • k.basisVector x 0 :=
    Metric.frame_span k hi' _
  have ht : k.coefficient f 0 0 x = jac (a.coord i) (a.coord x) x :=
    native_change a hi (a.mem x)
  rw [hv,he,ht,smul_smul,← jac_comp (a.admitted i) (a.admitted x) hc hi (a.mem x) hx]

def frame : (canonical a).data.Frame (region c) where
  basis := blade a hc
  sections j := by
    rw [Subsingleton.elim j 0]
    apply ((canonical a).data.section_iff _).mpr
    intro x hx
    have h := jac_good (a.admitted x) hc (a.mem x) hx
    have ht := (canonical a).data.good_write (i:=x) (a.mem x)
      (h.smul (good_const (Pi.single (0:Fin 1) (1:ℂ))))
    apply Atlas.RegularAt.congr ht
    filter_upwards [c.open_source.eventually_mem hx,
      (a.coord x).open_source.eventually_mem (a.mem x)] with y hy hi
    change y ∈ region c at hy
    rw [Presentation.extend,dite_eq_left hy,blade_value a hc hy hi,map_smul]
    rw [← Metric.native_column (L:=(canonical a).data) x hi]
    rfl

end ANNS.ChapterIII.ComplexGeometry.CanonicalCoordinates
