module

public import ANNS.ChapterIII.TangentMetricCoordinate
public import ANNS.ChapterIII.TangentMetricOrder
public import ANNS.ChapterIII.CurveCoordinateSum

/-! # ANNS v1.2 p.517, III.2.178. The winding index in any coordinate is minus the Weil multiplicity -/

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

omit [T2Space X] [SecondCountableTopology X] [ConnectedSpace X] in
theorem form_analytic (hi : x ∈ (b.coord i).source) :
    AnalyticAt ℂ (localForm b η i ∘ coordPath b i x) 0 :=
  coordPath_analytic b hi (coefficient_good (Tangent.cotangent b) η (j:=i) hi)

include hη in
theorem real_index (hi : x ∈ (b.coord i).source) :
    HasIndex (vectorCoord b η g i x) 0 (-(mult (Tangent.cotangent b) η x : ℤ)) := by
  have hm := coefficient_order b (Tangent.cotangent b) η hη (j:=i) hi hi
  exact metric_dual_index (form_analytic b η hi) hm
    ((weight_smooth b g hi).mono fun _ h ↦ h.continuousAt) (weight_ne b g hi)
    (vectorCoord_eq b η g hi)

theorem index_weil (hi : x ∈ (b.coord i).source) :
    HasIndex (vectorCoord b η g i x) 0
      (-(CurveIndex.order A.manifold (A.pure_iff.mpr b)
        (weilZeros (Tangent.cotangent b) η hη) x)) := by
  rw [weil_order b]
  exact real_index b η g hη hi

include hη in
theorem index_eq_iff (hi : x ∈ (b.coord i).source) (n : ℤ) :
    HasIndex (vectorCoord b η g i x) 0 n ↔ n = -(mult (Tangent.cotangent b) η x : ℤ) := by
  have h := real_index b η g hη hi
  exact ⟨fun hn ↦ hn.unique h,fun en ↦ en.symm ▸ h⟩

include hη in
theorem invariant {j : X} (g' : (Tangent.bundle b).data.Metric)
    (hi : x ∈ (b.coord i).source) (hj : x ∈ (b.coord j).source) (n : ℤ) :
    HasIndex (vectorCoord b η g i x) 0 n ↔ HasIndex (vectorCoord b η g' j x) 0 n :=
  (index_eq_iff b η g hη hi n).trans (index_eq_iff b η g' hη hj n).symm

end ANNS.ChapterIII.ComplexGeometry.CurveMetricDual
