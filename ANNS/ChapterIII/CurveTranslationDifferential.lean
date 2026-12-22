module

public import ANNS.ChapterIII.CanonicalCoordinateDisplay
public import ANNS.ChapterIII.KodairaSectionSpace

/-! # ANNS v1.2 p.517, III.2.178. Local differentials in translation charts -/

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
namespace ANNS.ChapterIII.ComplexGeometry.EllipticDifferential

open TopologicalSpace Atlas HolBundle HolBundle.Presentation
open ComplexTangent Tangent Bidegree Bidegree.WithFrame Bidegree.WithFrame.Connection
open scoped ContDiff ComplexOrder

open CanonicalCoordinates KodairaEmbedding
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {A : Atlas X} {B : Atlas Y}
    (b : A.Pure 1)


variable {c d : OpenPartialHomeomorph X (H 1)} {x : X}

theorem jac_translation {z : H 1}
    (he : d ∘ c.symm =ᶠ[𝓝 (c x)] fun w ↦ w + z) : jac c d x = 1 := by
  have hj : Jacobian.hol (d ∘ c.symm) (c x) = Jacobian.hol id (c x) := by
    have hd := hasFDerivAt_id (𝕜:=ℂ) (c x)
    exact congrArg (fun t : H 1 →L[ℂ] H 1 ↦ LinearMap.toMatrix' t.toLinearMap)
      ((he.fderiv_eq (𝕜:=ℂ)).trans ((hd.add_const z).fderiv.trans hd.fderiv.symm))
  rw [jac,hj,Jacobian.hol_id,Matrix.det_one]

/-- The local generators agree on the overlap, without a multiplier. -/
theorem equal_dz (hc : A.Admits ⟨1,c⟩) (hd : A.Admits ⟨1,d⟩)
    (hx : x ∈ c.source) (hy : x ∈ d.source)
    (he : ∃ z, d ∘ c.symm =ᶠ[𝓝 (c x)] fun w ↦ w + z) :
    (CanonicalCoordinates.frame b hd).basis ⟨x,hy⟩ 0 =
      (CanonicalCoordinates.frame b hc).basis ⟨x,hx⟩ 0 := by
  obtain ⟨z,hz⟩ := he
  have h := vector_change b hc hd hx hy
  rw [jac_translation hz,one_smul,Display.basisVector,Display.basisVector,
    (display b hd).frame.column hy,(display b hc).frame.column hx] at h
  exact h

end ANNS.ChapterIII.ComplexGeometry.EllipticDifferential
