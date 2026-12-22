module

public import ANNS.ChapterIII.UniformDirTest

/-! # ANNS III.2.176. Extension by zero along a chart, in either direction. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 230000
set_option maxRecDepth 5200

open Function Filter Set Metric
open scoped Topology Classical ComplexConjugate
namespace ANNS.ChapterIII.Uniformization

variable {z w a b : ℂ} {U V : Set ℂ} {f g : ℂ → ℂ} {r : ℝ}

open ComplexTangent ComplexGeometry ComplexGeometry.Atlas
open ComplexGeometry.TranslationCurve (chart good_chart_iff)
open ComplexGeometry.Tangent (disk diskAtlas)

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  {A : Atlas X} {B : Atlas Y} {x i : X} {F : X → ℂ} {G : Y → X}

open MeasureTheory TopologicalSpace
open TranslationCurve (jac)
open Hypersurface (plane)
open scoped ENNReal ContDiff

namespace Surface

variable {p j : X} {S T : Set X} {D : Surface A}

variable {u v : X → ℝ} {W Z : X → ℂ} {h : ℝ → ℝ}

def move (e : OpenPartialHomeomorph X Y) (h : X → ℝ) : Y → ℝ :=
  e.target.indicator (h ∘ e.symm)

theorem move_eq {e : OpenPartialHomeomorph X Y} {y : Y} (hy : y ∈ e.target) :
    move e u =ᶠ[𝓝 y] u ∘ e.symm :=
  (e.open_target.eventually_mem hy).mono fun _ h => indicator_of_mem h _

theorem support_move [T2Space Y] {e : OpenPartialHomeomorph X Y}
    (hk : HasCompactSupport u) (he : tsupport u ⊆ e.source) :
    tsupport (move e u) ⊆ e '' tsupport u := by
  apply closure_minimal _ (hk.image_of_continuousOn (e.continuousOn.mono he)).isClosed
  intro y hy
  by_cases h : y ∈ e.target
  · refine ⟨e.symm y,subset_closure ?_,e.right_inv h⟩
    exact fun h' => hy ((move_eq h).eq_of_nhds.trans h')
  exact (hy (indicator_of_notMem h _)).elim

theorem compact_move [T2Space Y] {e : OpenPartialHomeomorph X Y}
    (hk : HasCompactSupport u) (he : tsupport u ⊆ e.source) : HasCompactSupport (move e u) :=
  (hk.image_of_continuousOn (e.continuousOn.mono he)).of_isClosed_subset
    (isClosed_tsupport _) (support_move hk he)

theorem Test.move_smooth (hv : D.Test v) (he : tsupport v ⊆ (D.c i).source) :
    ContDiff ℝ ∞ (move (D.c i) v) := by
  apply contDiff_iff_contDiffAt.mpr
  intro z
  by_cases h : z ∈ (D.c i).target
  · exact ((hv.smooth _).at_symm h).congr_of_eventuallyEq (move_eq h)
  have hn : z ∉ tsupport (move (D.c i) v) := fun hm =>
    h (((D.c i).mapsTo.mono_left he).image_subset (support_move hv.compact he hm))
  exact contDiffAt_const.congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.mp hn)

theorem pull_test [T2Space X] {v : ℂ → ℝ} (hv : ContDiff ℝ ∞ v) (hk : HasCompactSupport v)
    (he : tsupport v ⊆ (D.c i).target) : D.Test (move (D.c i).symm v) := by
  have h := support_move (e:=(D.c i).symm) hk he
  refine ⟨fun x => ?_,compact_move hk he⟩
  by_cases hx : x ∈ (D.c i).source
  · exact (C.pull (g:=v) hx hv.contDiffAt).congr (move_eq (u:=v) (e:=(D.c i).symm) hx).symm
  exact C.zero_of_out (fun hm => hx (((D.c i).symm.mapsTo.mono_left he).image_subset (h hm))) D

end Surface

end ANNS.ChapterIII.Uniformization
