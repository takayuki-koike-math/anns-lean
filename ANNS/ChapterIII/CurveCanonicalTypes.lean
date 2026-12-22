module

public import ANNS.ChapterIII.CurveSphereCover

/-! # ANNS III.2.177. Trivial and positive canonical bundles distinguish genera 1 and > 1 -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 220000

open Set Filter Function
open scoped Topology Classical
namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.CurveIndex

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent
open ANNS.ChapterII.SheafModules
open OrderedCech OrderedCech.Comparison
attribute [local instance] OrderedCech.has_ext
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5400
open Descent
variable {R : LocRingSpC}

open HolBundle HolBundle.Presentation HolBundle.Presentation.Hodge
open ANNS.NonnegativeCohomology
variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    {A : ComplexGeometry.Atlas X} (b : A.Pure 1)

attribute [local instance] carrierCompact
variable [SecondCountableTopology X] [ConnectedSpace X]
open Cartier Cartier.Twist Principal KodairaEmbedding
variable (L : HolBundle.Object A 1)

theorem class_zero_of_effective_small (u : Picard.Classes A.object)
    (h : algebraicDegree b u ≤ 0) (hn : hZero A.object u ≠ 0) : u = 0 := by
  revert hn h
  refine Quotient.inductionOn u ?_
  rintro ⟨M,m⟩ h hn
  change lineClass M m = 0
  by_contra he
  have hv (s : (sections A.object).obj M) : s = 0 :=
    by_contra fun hs => he (trivial_of_section b m h s hs)
  exact hn ((Scalar.zero_iff _ _ (finite_pair b m).1).mpr
    ⟨fun s t => (hv s).trans (hv t).symm⟩)

theorem genus_one_iff_canonical :
    genus A = 1 ↔ canonicalClass b = 0 := by
  constructor
  · intro h
    apply class_zero_of_effective_small b
    · rw [canonical_degree,h]
      norm_num
    rw [hZero_canonical,h]
    decide
  intro h
  rw [← hZero_canonical b,h,hZero_trivial b]

theorem genus_one_iff_frame :
    genus A = 1 ↔ Nonempty ((Tangent.canonical b).data.Frame ⊤) := by
  rw [← Presentation.trivial_iff_frame,Line.trivial_iff,genus_one_iff_canonical b]
  rfl

theorem genus_gt_one_iff_positive :
    1 < genus A ↔
      ∃ g : (Tangent.canonical b).data.Metric,g.IsPositive := by
  rw [positive_iff_degree b]
  change 1 < genus A ↔ 0 < algebraicDegree b (canonicalClass b)
  rw [canonical_degree]
  omega

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.CurveIndex
