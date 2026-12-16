module

public import ANNS.ChapterII.FaceNeighborhoodThreshold

/-! # ANNS II.3.117. Barycentric bounds control the least threshold even in an infinite complex. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.FaceNeighborhood

open ANNS.SimplicialStars OrderedCech.TopologicalComparison.Barycentric
open Set Topology Filter
open scoped Classical unitInterval
universe u v
variable {ι : Type u} {K : PreAbstractSimplicialComplex ι} (Δ : Set (Finset ι))
    {x y : realization K} {s : Finset ι} {a b : ℝ}

theorem height_mono (ha : 0 ≤ a) (h : ∀ i, a * x.val i ≤ y.val i) :
    a * height Δ x ≤ height Δ y := by
  rcases ha.eq_or_lt with e|hp
  · rw [← e,zero_mul]
    exact height_nonneg _ _
  obtain ⟨h₀,t,ht,h₁⟩ := fits Δ y
  apply (le_div_iff₀' hp).mp
  exact height_le Δ ⟨div_nonneg h₀ ha,t,ht,fun i hi ↦
    (le_div_iff₀' hp).mpr ((h i).trans (h₁ i hi))⟩

theorem height_bound (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : ∀ i, y.val i ≤ a * x.val i + b) :
    height Δ y ≤ a * height Δ x + b := by
  obtain ⟨h₀,t,ht,h₁⟩ := fits Δ x
  exact height_le Δ ⟨add_nonneg (mul_nonneg ha h₀) hb,t,ht,fun i hi ↦
    (h i).trans (add_le_add (mul_le_mul_of_nonneg_left (h₁ i hi) ha) le_rfl)⟩

theorem continuous_height : Continuous (height (K := K) Δ) := by
  refine continuous_iff_continuousAt.mpr fun x ↦ Metric.tendsto_nhds.mpr ?_
  intro ε hε
  have hl : Tendsto (fun m ↦ scale m * height Δ x) atTop (𝓝 (height Δ x)) := by
    simpa using scale_tendsto.mul_const (height Δ x)
  have hu : Tendsto (fun m ↦ scale m * height Δ x + (1 - scale m)) atTop (𝓝 (height Δ x)) := by
    simpa using hl.add (tendsto_const_nhds (x := (1:ℝ)) |>.sub scale_tendsto)
  obtain ⟨m,hm,hm'⟩ := ((hl.eventually (Ioi_mem_nhds (sub_lt_self _ hε))).and
    (hu.eventually (Iio_mem_nhds (lt_add_of_pos_right _ hε)))).exists
  filter_upwards [(isOpen_cell x m).mem_nhds (mem_cell x m)] with y hy
  rw [Real.dist_eq,abs_lt]
  constructor
  · have h : height Δ x - ε < scale m * height Δ x := hm
    linarith [height_mono Δ (scale_nn m) (fun i ↦ (coordinate_bounds hy i).1)]
  · have h : scale m * height Δ x + (1 - scale m) < height Δ x + ε := hm'
    linarith [height_bound Δ (scale_nn m) (sub_nonneg.mpr (scale_lt m).le)
      (fun i ↦ (coordinate_bounds hy i).2)]

end ANNS.ChapterII.FaceNeighborhood
