module

public import ANNS.ChapterIII.PolydiscSeries

/-! # ANNS III.1.23 and (112). Ordinary coordinates and selected variables -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 360000

namespace ANNS.ChapterIII.PowerSeries

open Filter Set Metric
open scoped Topology NNReal Classical

open Hardy
variable {ι : Type} [Fintype ι]
variable {D : Set (W ι)} {x : W ι} {R s : ι → ℝ} {f : W ι → ℂ}
    {P : FormalMultilinearSeries ℂ (W ι) ℂ} {c : (ι → ℕ) → ℂ}

theorem remark_1_23_coordinates {g : (ι → ℂ) → ℂ} (hR : ∀ i, 0 < R i)
    (hg : AnalyticOnNhd ℂ g {z | ∀ i, ‖z i‖ < R i}) :
    ∃ c : (ι → ℕ) → ℂ,
    (∀ z : ι → ℂ, (∀ i, ‖z i‖ < R i) →
      Summable (fun a ↦ ‖c a * ∏ i, z i ^ a i‖) ∧
      HasSum (fun a ↦ c a * ∏ i, z i ^ a i) (g z)) ∧
      TendstoLocallyUniformlyOn (fun T : Finset (ι → ℕ) ↦ fun z ↦ ∑ a ∈ T, c a * ∏ i, z i ^ a i)
        g atTop {z | ∀ i, ‖z i‖ < R i} := by
  let L := EuclideanSpace.equiv ι ℂ
  have hh : AnalyticOnNhd ℂ (g ∘ L) (polydisc R) :=
    fun w hw ↦ (hg (L w) hw).comp (L.analyticAt _)
  obtain ⟨c,hc,ht⟩ := remark_1_23 hR hh
  refine ⟨c,fun z hz ↦ ?_,?_⟩
  · exact hc (L.symm z) hz
  · intro V hV z hz
    obtain ⟨t,htz,h⟩ := ht V hV (L.symm z) hz
    have hm : MapsTo L.symm {z | ∀ i, ‖z i‖ < R i} (polydisc R) := fun _ h ↦ h
    refine ⟨L.symm ⁻¹' t,(L.symm.continuous.continuousWithinAt.tendsto_nhdsWithin hm) htz,?_⟩
    filter_upwards [h] with T hT y hy using hT (L.symm y) hy

theorem formula_112 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] {K : Set E} [CompactSpace ↥K] [Nonempty ι] {r : ℝ}
    {g : E × W ι → ℂ} (hr : 0 < r) (hg : RegularOn K r g) :
    ∃ c : E → (ι → ℕ) → ℂ, (∀ a, AnalyticOnNhd ℂ (fun z ↦ c z a) K) ∧
      ∀ z ∈ K, Expands (fun w ↦ g (z,w)) (c z) (ball 0 r) ∧
        ∀ w ∈ closedBall (0 : W ι) r, HasSum (fun k ↦ block (c z) k w) (g (z,w)) := by
  obtain ⟨c,hc,he⟩ := analytic_coefficients hr hg
  refine ⟨c,hc,?_⟩
  intro z hz
  have ha := slice_regular hg hz
  obtain ⟨P,hP⟩ := ha 0 (mem_closedBall_self hr.le)
  rw [he z hz P hP]
  exact ⟨expands_on_solid isOpen_ball (solid_ball r) (ha.mono ball_subset_closedBall) hP,
    fun w hw ↦ hasSum_blocks ha hP (show ‖w‖ ≤ r by simpa [mem_closedBall] using hw)⟩

end ANNS.ChapterIII.PowerSeries
