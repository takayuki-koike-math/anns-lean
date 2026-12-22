module

public import ANNS.ChapterIII.NadelFiniteBall

/-! # ANNS III.2.134. Finite generation at every positive-dimensional nonpolar point -/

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


variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]
    {φ : X → EReal} {f : X → ℂ} {x : X} {μ : Measure X}

open Atlas ComplexTangent HodgeVolume
variable {A : Atlas X} {B : Atlas Y} {k n : ℕ}

open ChartModel Plurisubharmonic AnalyticGeometry.Exhaustion
open _root_.Metric
variable [SigmaCompactSpace X] {b : A.Pure k} (g : Fundamental.Metric b)
    {d : OpenPartialHomeomorph X (H (n+1))} (hd : A.Admits ⟨n+1,d⟩)
    {Ω : Opens (H (n+1))} {p : H (n+1)} {r R s : ℝ} {u : X → WithBot ℝ}

omit [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X] in
theorem smaller_target (d : OpenPartialHomeomorph X (H (n+1))) {D : Set (H (n+1))}
    (ho : IsOpen D) (hD : D ⊆ d.target) :
    (d.symm.restrOpen D ho).symm.target = D := inter_eq_self_of_subset_right hD

include hd in
theorem finite_positive (hx : x ∈ d.source) (h : A.PshOn u univ)
    (hn : x ∈ closure {y | u y ≠ ⊥}) : (pshIdeal (dV g) h).FiniteAt x := by
  let p := d x
  obtain ⟨δ,hδ,hΩ⟩ := _root_.Metric.isOpen_iff.mp d.open_target p (d.map_source hx)
  let Ω : Opens (H (n+1)) := ⟨ball p δ,isOpen_ball⟩
  let R := δ/2
  let r := R/2
  have hR : closedBall p R ⊆ Ω := closedBall_subset_ball (half_lt_self hδ)
  have hr : 0 < r := half_pos (half_pos hδ)
  obtain ⟨s,hs,hD⟩ := small_ball isOpen_ball (mem_ball_self (x := p) hr)
  have hD' := hD.trans ((ball_subset_closedBall.trans
    (closedBall_subset_closedBall (half_lt_self (half_pos hδ)).le)).trans (hR.trans hΩ))
  let D := region p s
  let e := (d.symm.restrOpen D (region_open p s)).symm
  have he : A.Admits ⟨n+1,e⟩ := admits_of_inverse e
    (fun _ hy ↦ good_chart hd hy.1) (fun _ hz ↦ inverse_regular hd hz.1)
  have ht : e.target = D := smaller_target d (region_open p s) hD'
  have hx' : x ∈ e.source := ⟨hx,by
    change distanceSq p p < s
    rwa [(distance_zero p p).mpr rfl]⟩
  have hu : Psh Ω (u ∘ d.symm) :=
    (psh_coords hd h).mono fun _ hz ↦ ⟨hΩ hz,trivial⟩
  have hc : _root_.IsPreconnected (Ω : Set (H (n+1))) := (convex_ball p δ).isPreconnected
  obtain ⟨z,hz,hz'⟩ := _root_.mem_closure_iff.mp ((closure_coords
    (a := ⟨n+1,d⟩) hx).mpr hn) Ω Ω.isOpen (mem_ball_self hδ)
  exact finite_ball_chart g he hx' h hu hc ⟨z,hz,hz'⟩ (half_lt_self (half_pos hδ))
    (ht.subset.trans hD) hR ht

end Multiplier

end ANNS.ChapterIII.ComplexGeometry
