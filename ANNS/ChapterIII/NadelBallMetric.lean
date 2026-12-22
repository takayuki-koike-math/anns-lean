module

public import ANNS.ChapterIII.NadelEuclideanMetric
public import ANNS.ChapterIII.ExhaustionBall

/-! # ANNS III.2.134. Logarithmic exhaustion and complete Kähler metric on a coordinate ball -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry
open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed Filter Set MeasureTheory
open WeightedIntegral
open scoped Topology Classical ENNReal

namespace Multiplier

open PointBlowup Hardy ComplexTangent HodgeVolume
open scoped ContDiff NNReal
variable {X : Type} [TopologicalSpace X] {A : Atlas X} {x : X} {n k : ℕ}
    (c : Center A x n)


open Atlas Atlas.Pure Plurisubharmonic

open Fundamental Fundamental.Metric Plurisubharmonic.Chain Plurisubharmonic.Strict
open OneOne
open scoped ComplexOrder
variable {b : A.Pure n} {d : OpenPartialHomeomorph X (H n)}
    (hd : A.Admits ⟨n,d⟩) (hs : ∀ y,y ∈ d.source) {f : H n → ℝ}

theorem euclidean_kahler (b : A.Pure n) : (euclideanMetric hd hs b).Kahler := by
  intro x
  apply ((euclideanMetric hd hs b).at_point_iff x).mpr
  have ha := b.admitted x
  have hz := (b.coord x).map_source (b.mem x)
  have hf := realC_of_chart hd hs smooth_square.contDiffOn
  have he : NormalCoordinates.form (b.matrixIn (euclideanMetric hd hs b).val (b.coord x)) =ᶠ[𝓝 (b.coord x x)]
      NormalCoordinates.form (matrix ((Strict.square ∘ d) ∘ (b.coord x).symm)) := by
    filter_upwards [globalLevi_near (h := b) hf ha hz] with y hy
    change NormalCoordinates.form (b.matrixIn (globalLevi b (Strict.square ∘ d)) (b.coord x)) y = _
    simp only [NormalCoordinates.form,hy]
  rw [he.extDeriv_eq]
  exact hessian_closed ((realC_iff ha (b.mem x)).mp (hf x trivial))

open AnalyticGeometry.Exhaustion
variable [T2Space X] {p : H n} {r : ℝ}

include hd hs in
theorem coordinate_exhaustion (ht : d.target = region p r) :
    PshExhaustion A (logarithmic p r 0 ∘ d) := by
  have hf := log_smooth p r 0
  have hp := (log_strict p r 0).psh
  rw [← ht] at hf hp
  refine ⟨realC_of_chart hd hs hf,?_,?_⟩
  · intro y _
    apply (psh_iff hd (hs y)).mpr
    refine ⟨_,d.open_target,d.map_source (hs y),hp.congr d.open_target ?_⟩
    exact fun z hz ↦ congrArg (Plane.ofReal (logarithmic p r 0)) (d.right_inv hz).symm
  intro t
  have hi := log_compact p r 0 t
  rw [← ht] at hi
  have hk := hi.image_of_continuousOn (d.continuousOn_symm.mono inter_subset_left)
  refine hk.of_isClosed_subset isClosed_closure (closure_minimal ?_ hk.isClosed)
  exact fun y hy ↦ ⟨d y,⟨d.map_source (hs y),(show logarithmic p r 0 (d y) < t from hy).le⟩,d.left_inv (hs y)⟩

include hd hs in
theorem complete_on_chart (b : A.Pure n) (ht : d.target = region p r) :
    ∃ g : Fundamental.Metric b,g.Complete ∧ g.Kahler :=
  complete_of_exhaustion (euclideanMetric hd hs b) (coordinate_exhaustion hd hs ht)
    (euclidean_kahler hd hs b)

end Multiplier

end ANNS.ChapterIII.ComplexGeometry
