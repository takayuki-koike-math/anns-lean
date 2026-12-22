module

public import ANNS.ChapterIII.TangentRealIndex
public import ANNS.ChapterIII.SphereTangentClass

/-! # ANNS v1.2 p.517, III.2.178. Choosing a nonzero 1-form from its Hodge dimension -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5600
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 250000

open Set Filter ANNS.ChapterIII
open scoped Topology Classical ENat
namespace ANNS.ChapterIII.ComplexGeometry.CurveMetricDual

open ComplexTangent TopologicalSpace Atlas HolBundle HolBundle.Presentation KodairaEmbedding
open CurveLocalOrder
open scoped ContDiff ComplexConjugate ComplexOrder
variable {X : Type} [TopologicalSpace X] {A : Atlas X} (b : A.Pure 1)
    (η : Global (Tangent.cotangent b)) (g : (Tangent.bundle b).data.Metric)
    {i x : X}



open AnalyticGeometry AnalyticGeometry.CurveIndex
open TangentIndex
variable [T2Space X] [SecondCountableTopology X] [ConnectedSpace X]
    (hη : η ≠ 0)

attribute [local instance] CurveIndex.carrierCompact
variable [CompactSpace X]

/- The cotangent bundle in the calculation has the canonical class. -/
omit [T2Space X] [SecondCountableTopology X] [ConnectedSpace X] [CompactSpace X] in
theorem cotangent_class : Line.cl (Tangent.cotangent b) = canonicalClass b :=
  (SphereDifferential.canonical_cotangent b).symm

omit [SecondCountableTopology X] in
theorem form_dimension :
    Module.finrank ℂ (Global (Tangent.cotangent b)) = genus A := by
  let L := Tangent.cotangent b
  refine (hzero L).finrank_eq.symm.trans ?_
  refine (hZero_group (A:=A) L.rank).symm.trans ?_
  change hZero A.object (Line.cl (Tangent.cotangent b)) = _
  rw [cotangent_class,hZero_canonical]

omit [SecondCountableTopology X] in
theorem exists_differential (hp : 0 < genus A) :
    ∃ ξ : Global (Tangent.cotangent b), ξ ≠ 0 := by
  let L := Tangent.cotangent b
  have h : 0 < Module.finrank ℂ (Global L) := hp.trans_eq (form_dimension b).symm
  let _ := finite_global L
  let _ : Nontrivial (Global L) := Module.finrank_pos_iff.mp h
  exact exists_ne 0

abbrev singularities : Finset X := zeros b (Tangent.cotangent b) η hη

theorem singularities_eq :
    (singularities b η hη : Set X) = {x | V b η g x = 0} := by
  ext x
  exact (mem_zeros b (Tangent.cotangent b) η hη x).trans (V_zero b η g x).symm

theorem sum_orders :
    ∑ x ∈ singularities b η hη, (mult (Tangent.cotangent b) η x : ℤ) =
      algebraicDegree b (canonicalClass b) :=
  (mult_sum b (Tangent.cotangent b) η hη).trans (congrArg (algebraicDegree b) (cotangent_class b))

end ANNS.ChapterIII.ComplexGeometry.CurveMetricDual
