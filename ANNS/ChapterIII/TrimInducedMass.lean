module

public import ANNS.ChapterIII.TestExtensionMap

/-! # ANNS III.2.100. Localizing a sheet above a closed region does not change the action on tests inside it -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1670000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Restriction

open ComplexTangent TopologicalSpace Filter Set MeasureTheory
open Atlas.Paired (Model)
open Bidegree Frame Positivity Plurisubharmonic
open scoped ComplexConjugate Classical ComplexOrder Matrix TensorProduct Topology ContDiff
open scoped BoundedContinuousFunction

variable {n p q k : ℕ} {Ω U V : Opens (H n)} {u v : H n → WithBot ℝ}
    {g r : H n → ℝ}

namespace Piece

variable (P : Piece p n)

variable {D : Set (H n)}

def trim (hc : IsClosed D) : Piece p n where
  box := P.box ∩ P.F ⁻¹' D
  compact := P.compact.of_isClosed_subset
    (P.point.preimage_isClosed_of_isClosed P.compact.isClosed hc) inter_subset_left
  F := P.F
  L := P.L
  w := P.w
  point := P.point.mono inter_subset_left
  frame := P.frame.mono inter_subset_left
  weight := P.weight.mono inter_subset_left
  nonneg := fun z hz ↦ P.nonneg z hz.1

theorem trim_mass (hc : IsClosed D) (hg : P.L1 g) : (P.trim hc).L1 g :=
  IntegrableOn.mono_set hg inter_subset_left

theorem trim_admissible (hc : IsClosed D) (hu : P.Admissible u) : (P.trim hc).Admissible u :=
  ⟨ae_mono (Measure.restrict_mono_set _ inter_subset_left) hu.finite,P.trim_mass hc hu.integrable⟩

theorem trim_integral (hi : Ω ≤ U) (hc : IsClosed D) (hs : (Ω : Set (H n)) ⊆ D)
    (hg : P.L1 g) (η : Field (Test Ω) n) :
    P.integral hg (push hi η) = (P.trim hc).integral (P.trim_mass hc hg) η := by
  change (∫ z in P.box,P.atPoint g (push hi η) z) =
    ∫ z in (P.trim hc).box,P.atPoint g η z
  have he : P.atPoint g (push hi η) = P.atPoint g η := by
    funext z
    rw [atPoint,ev_push,atPoint]
  rw [he]
  apply setIntegral_eq_of_subset_of_ae_sdiff_eq_zero P.compact.measurableSet.nullMeasurableSet
    inter_subset_left
  filter_upwards with z hz
  have hz' : P.F z ∉ Ω := fun h ↦ hz.2 ⟨hz.1,hs h⟩
  rw [atPoint,Frame.ev_zero _ hz',map_zero,mul_zero]

end Piece

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Restriction
