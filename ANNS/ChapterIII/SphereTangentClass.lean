module

public import ANNS.ChapterIII.SphereVectorDivisor
public import ANNS.ChapterIII.LineBundleOperations
public import ANNS.ChapterIII.CurveRiemannRochFormula

/-! # ANNS v1.2 p.517, III.2.178. On a curve the canonical class is the negative tangent class -/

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


open CategoryTheory AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed
open ANNS.ChapterII.SheafModules
open Descent
open Descent.Frame (sec resM)
open AnalyticGeometry.CurveIndex AnalyticGeometry.LocalEquation
open QuotientCoherence (germAt)

open OrderedCech OrderedCech.Comparison
attribute [local instance] OrderedCech.has_ext

/-- The transitions agree on the original cover, with both frames in rank one. -/
theorem frame_agreement (i j : X) (W : Opens X) (hi : W ≤ window b i) (hj : W ≤ window b j) :
    (canonical b).data.frames.line.atlas.g i j hi hj =
      (cotangent b).data.frames.line.atlas.g i j hi hj := by
  apply Subtype.ext
  funext y
  refine (Tangent.canonical_cech b i j hi hj y).trans ?_
  refine Eq.trans ?_ (Line.cech_transition (cotangent b) i j hi hj y).symm
  rw [Tangent.cotangent_change b i j (hi y.property) (hj y.property),
    Matrix.det_fin_one,Matrix.transpose_apply]

theorem canonical_cotangent : Line.cl (canonical b) = Line.cl (cotangent b) := by
  let c := (canonical b).data.frames.line
  let d := (cotangent b).data.frames.line
  apply (class_eq_iff (canonical b).rank (cotangent b).rank).mpr
  apply (c.remark_3_104_iso_iff d).mpr
  refine congrArg (leg (units A.object.space.toRingedSpace).obj 1 c.total)
    (cl_eq_mk c.a d.a _ _ ?_)
  funext t
  let K := c.atlas
  let O := d.atlas
  obtain ⟨i,j,rfl⟩ : ∃ i j, t = ![i,j] := ⟨t 0,t 1,by funext u; fin_cases u <;> rfl⟩
  let W := meet K.U ![i,j]
  have hi : W ≤ K.U i := fun _ hx ↦ hx 0
  have hj : W ≤ K.U j := fun _ hx ↦ hx 1
  have q : edge (units A.object.space.toRingedSpace).obj K.U K.a i j hi hj =
      K.a ![i,j] := res_id _ _
  have q' : edge (units A.object.space.toRingedSpace).obj O.U O.a i j hi hj =
      O.a ![i,j] := res_id _ _
  change K.a ![i,j] = O.a ![i,j]
  rw [← q,← q']
  apply (unitSection A.object.space.toRingedSpace W).injective
  apply Additive.toMul.injective
  apply Units.ext
  exact frame_agreement b i j W hi hj

theorem canonical_tangent : canonicalClass b = -Line.cl (Tangent.bundle b) :=
  (canonical_cotangent b).trans (Line.dual_class (Tangent.bundle b))

end ANNS.ChapterIII.ComplexGeometry.SphereDifferential
