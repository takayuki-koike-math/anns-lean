module

public import ANNS.ChapterIII.EllipticVariationNoLift
public import ANNS.ChapterIII.BundlePartitionWeights
public import ANNS.ChapterIII.SmoothFieldSections

/-! # ANNS Exercise III.1. The partition-of-unity construction preserves the projection -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 220000

open Set Filter Function Metric TopologicalSpace
open scoped Classical Topology ContDiff
namespace ANNS.ChapterIII.EllipticVariation

open ComplexGeometry ComplexTangent ANNS
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5600

local instance : Fact (0 < (1:ℝ)) := ⟨by norm_num⟩

variable {u v : Pair} {t z : ℂ}

variable {x y w : Total} {p q : Torus} {a : H 2}

open AnalyticGeometry.Adjunction HolBundle HolBundle.Presentation
open scoped Manifold

local instance charts : ChartedSpace (H 2) Total := pure.charted
abbrev Windows (x : Total) := (TX.data.U x : Set Total)
abbrev Weights (K : Set Total) := CompactSmoothPartition (E:=H 2) Windows K
variable {K : Set Total} (P : Weights K) (c : ℂ)

def glue (x : Total) : TX.V x :=
  ∑ i,(P.weight i x : ℂ) • localField (P.chart i) c x

theorem push_glue (hx : x ∈ K) :
    push x (glue P c x) = direction c (project x) := by
  have hw : (∑ i,(P.weight i x : ℂ)) = 1 := by
    rw [← Complex.ofReal_sum,P.sum_eq_one x hx,Complex.ofReal_one]
  rw [glue,map_sum]
  conv_rhs => rw [← one_smul ℂ (direction c (project x)),← hw,Finset.sum_smul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul]
  by_cases h : P.weight i x = 0
  · rw [h,Complex.ofReal_zero,zero_smul,zero_smul]
  have hi : x ∈ TX.data.U (P.chart i) := P.subordinate i (subset_tsupport _ h)
  congr 1
  apply (horizontal (y:=P.chart i) hi _).mpr
  rw [localField,TX.data.read_write hi]
  rfl

theorem glue_obstruction (hK : project ⁻¹' {center} ⊆ K) (hc : c ≠ 0) :
    ∃ x ∈ project ⁻¹' {center},¬TX.data.Good (glue P c) x := by
  by_contra! hh
  exact hc (speed_zero (glue P c) (fun z => hh (fiber z) rfl)
    (fun z => push_glue P c (x:=fiber z) (hK rfl)))

end ANNS.ChapterIII.EllipticVariation
