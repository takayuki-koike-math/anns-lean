module

public import ANNS.ChapterIII.CupDimensionZero
public import ANNS.ChapterIII.CupEmptyTiling
public import ANNS.ChapterIII.CupAllSigned
public import ANNS.ChapterIII.CupAllInjective
public import ANNS.ChapterIII.CupAllDisjoint
public import ANNS.ChapterIII.CupSampleTiling

/-! # Existence of arbitrarily fine smooth oriented cells for ANNS III (202)–(203) -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 250000
set_option maxRecDepth 5400

open CategoryTheory Set Function Filter TopologicalSpace MeasureTheory
open scoped ContDiff Classical Topology Simplicial
open ANNS ANNS.SimplexCurrents ANNS.SimplexFormStokes
open ANNS.ChapterIII.ComplexTangent
open ANNS.ChapterIII.Bidegree ANNS.ChapterIII.Bidegree.WithFrame
namespace ANNS.ChapterIII.IntersectionCup
open ComplexGeometry ComplexGeometry.HolBundle ComplexGeometry.HolBundle.Presentation
open Bidegree.WithFrame.Connection ComplexGeometry.ChernProduct
open Dolbeault.ScalarForms Dolbeault.ScalarForms.Smooth.Flatness
open CurrentDR CurrentDR.Pairing
open ANNS.Integral.SimplicialCochains
open ANNS.SmallSingular (singular)
variable {M : TopCat.{0}} {A : Atlas M} {Y : SSet.{0}} {p q n : ℕ}

open ANNS.ChapterII ANNS.ChapterII.Ringed
open OrderedCech OrderedCech.Comparison OrderedCech.TopologicalComparison
open ExponentialSequence AnalyticGeometry HodgeVolume ChernData
open Matrix
attribute [local instance] OrderedCech.has_ext


namespace SmoothRetract
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {b : A.Pure n} (R : SmoothRetract b E) {δ : ℝ}

include R in
/-- A compact pure positive-dimensional atlas with a smooth Euclidean
retraction admits arbitrarily fine oriented cells. -/
theorem triangulable [T2Space M] [CompactSpace M] (hn : 0 < n) :
    Triangulable A (2*n) := by
  obtain ⟨η,hη,H⟩ := R.of_sample
  obtain ⟨δ,hδ,hB⟩ := R.samples hn
  have ht : ∀ᶠ t in 𝓝[>] (0 : ℝ), t < η := mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hη)
  obtain ⟨t,⟨B⟩,ht',hs,hi,hd⟩ := (hB.and (ht.and ((R.all_signed hδ).and
    ((R.all_injective hδ).and (R.all_disjoint hδ))))).exists
  intro I U hU
  exact H B ht' (hs B) (hi B) (hd B) U hU

end SmoothRetract

/-- Finite smooth oriented cells subordinate to each open cover, in the
precise sense of the intersection and cup product comparison. -/
theorem triangulable_of_pure [T2Space M] [CompactSpace M] (b : A.Pure n) :
    Triangulable A (2*n) := by
  intro I U hU
  rcases isEmpty_or_nonempty M with h | h
  · exact triangulable_of_empty b U hU
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact triangulable_zero b U hU
  obtain ⟨N,⟨R⟩⟩ := SmoothRetract.exists_euclidean b
  exact R.triangulable hn U hU

end ANNS.ChapterIII.IntersectionCup
