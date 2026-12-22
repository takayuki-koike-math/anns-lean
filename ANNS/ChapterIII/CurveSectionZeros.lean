module

public import ANNS.ChapterIII.CurveSectionDegree

/-! # ANNS v1.2 p.517, III.2.178. The finite sum of local holomorphic orders -/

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
namespace ANNS.ChapterIII.ComplexGeometry.CurveLocalOrder

open ComplexTangent VanishingOrder


open TopologicalSpace CategoryTheory AlgebraicGeometry Opposite
open ANNS.ChapterII ANNS.ChapterII.Ringed ANNS.ChapterII.SheafModules
open Atlas AnalyticGeometry LocalCoordinates
open QuotientCoherence (germAt)
variable {X : Type} [TopologicalSpace X] {A : Atlas X} (b : A.Pure 1)
    {i x : X} {U : Opens X}

open AnalyticGeometry.CurveIndex
open Descent Descent.Frame
open OrderedCech OrderedCech.Comparison
attribute [local instance] OrderedCech.has_ext

open HolBundle HolBundle.Presentation KodairaEmbedding
variable (L : HolBundle.Object A 1) (s : Global L) {j : L.data.I}

variable [T2Space X] [SecondCountableTopology X] [ConnectedSpace X]
    (hs : s ≠ 0)

attribute [local instance] CurveIndex.carrierCompact
variable [CompactSpace X]

def zeros : Finset X :=
  pointSupport A.manifold (A.pure_iff.mpr b) (weilZeros L s hs)

omit [CompactSpace X] in
include b hs in
theorem mult_zero_iff (y : X) : mult L s y = 0 ↔ ev L y s ≠ 0 := by
  rw [← order_zero_iff b L s y,← mult_eq b L s hs y,Nat.cast_eq_zero]

theorem mem_zeros (y : X) : y ∈ zeros b L s hs ↔ ev L y s = 0 := by
  change y ∈ pointSupport A.manifold (A.pure_iff.mpr b) (weilZeros L s hs) ↔ _
  rw [mem_pointSupport,← CurveIndex.order_ne A.manifold (A.pure_iff.mpr b),
    weil_order b L s hs,Ne,Int.natCast_eq_zero,mult_zero_iff b L s hs,not_not]

theorem zeros_coe :
    (zeros b L s hs : Set X) = {y | ev L y s = 0} :=
  Set.ext (mem_zeros b L s hs)

theorem mult_sum :
    ∑ y ∈ zeros b L s hs, (mult L s y : ℤ) = algebraicDegree b (Line.cl L) := by
  refine Eq.trans (b:=mass A.object (weilZeros L s hs)) ?_ ?_
  · rw [mass_sum A.manifold (A.pure_iff.mpr b)]
    exact Finset.sum_congr rfl (fun y _ ↦ (weil_order b L s hs y).symm)
  exact (divisor_value b (weilZeros L s hs)).symm.trans
    (congrArg (algebraicDegree b) (class_zeros L s hs))

include hs in
theorem degree_nonneg : 0 ≤ algebraicDegree b (Line.cl L) := by
  rw [← mult_sum b L s hs]
  exact Finset.sum_nonneg (fun _ _ ↦ Int.natCast_nonneg _)

end ANNS.ChapterIII.ComplexGeometry.CurveLocalOrder
