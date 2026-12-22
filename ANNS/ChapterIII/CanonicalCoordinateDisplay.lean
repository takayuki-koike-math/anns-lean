module

public import ANNS.ChapterIII.CanonicalCoordinateBlade

/-! # ANNS v1.2 p.516. Canonical coordinate frames obey the Jacobian law -/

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


variable (a : A.Pure 1) (hc : A.Admits ⟨1,c⟩) (hd : A.Admits ⟨1,d⟩)

def display : (canonical a).data.Display :=
  (canonical a).data.display ⟨1,c⟩ hc (frame a hc)

theorem base_iff : x ∈ (display a hc).base ↔ x ∈ c.source :=
  ⟨fun h ↦ h.1,fun h ↦ ⟨h,h⟩⟩

theorem target_iff (z : H 1) : z ∈ (display a hc).domain ↔ z ∈ c.target :=
  ⟨fun h ↦ h.1,fun h ↦ ⟨h,(base_iff a hc).mpr (c.map_target h)⟩⟩

theorem coordinate_vector (hx : x ∈ c.source) {i : X} (hi : x ∈ (a.coord i).source) :
    (display a hc).basisVector x 0 = jac (a.coord i) c x • (PoincareDescent.dz a i).basisVector x 0 :=
  ((frame a hc).column hx 0).trans (blade_value a hc hx hi)

theorem vector_change (hx : x ∈ c.source) (hy : x ∈ d.source) :
    (display a hd).basisVector x 0 = jac c d x • (display a hc).basisVector x 0 := by
  rw [coordinate_vector a hd hy (a.mem x),coordinate_vector a hc hx (a.mem x),
      smul_smul,← jac_comp (a.admitted x) hc hd (a.mem x) hx hy]

theorem display_change (hx : x ∈ c.source) (hy : x ∈ d.source) :
    (display a hc).coefficient (display a hd) 0 0 x = jac c d x := by
  let k := frame a hc
  change k.read x ((display a hd).basisVector x 0) 0 = jac c d x
  rw [vector_change a hc hd hx hy,map_smul,Pi.smul_apply]
  change jac c d x • k.read x (k.write x (Pi.single 0 1)) 0 = _
  rw [k.read_write hx,Pi.single_eq_same,smul_eq_mul,mul_one]

theorem display_native (i : X) (hi : x ∈ (a.coord i).source) :
    (display a (a.admitted i)).basisVector x 0 = (PoincareDescent.dz a i).basisVector x 0 := by
  rw [coordinate_vector a _ hi hi,jac_self hi,one_smul]

end ANNS.ChapterIII.ComplexGeometry.CanonicalCoordinates
