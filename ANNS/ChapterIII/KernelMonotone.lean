module

public import ANNS.ChapterIII.ShrinkingKernels
public import ANNS.ChapterI.ShellComparison

/-! # ANNS III.2.82. Monotonicity of the circular means from I.9 gives monotone smoothing. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 210000
namespace ANNS.ChapterIII.Plurisubharmonic.Mollifier

open ANNS.OneVariable Real Metric MeasureTheory Filter Set
open scoped Topology ContDiff Classical

open ComplexTangent Function TopologicalSpace
open scoped ENNReal Convolution

variable {n : ℕ} {U V : Set (H n)} {x y a : H n} {r s t : ℝ} {f g : H n → ℝ} {u : H n → WithBot ℝ}

theorem smooth_radius (hu : Psh U u) (hs : 0 < s) (hst : s ≤ t)
    (h : closedBall a t ⊆ U) (b : ℝ) :
    smooth s (cut b u) a ≤ smooth t (cut b u) a := by
  obtain ⟨hi,he⟩ := orbit_formula hu.upper hs ((closedBall_subset_closedBall hst).trans h) b
  obtain ⟨hj,he'⟩ := orbit_formula hu.upper (hs.trans_le hst) h b
  rw [← he,← he']
  refine avg_le hi hj ?_
  intro v hv
  by_cases h₀ : v = 0
  · rw [h₀,orbit_const,orbit_const]
  exact Radial.circle_mono (hu.slice a v h₀) (fun _ hz ↦ h (unit_slice hv a t hz)) b hs.le hst

theorem smooth_floor (hu : UpperSemicontinuousOn u U) (hs : 0 < s)
    (h : closedBall a s ⊆ U) {b c : ℝ} (hb : b ≤ c) :
    smooth s (cut b u) a ≤ smooth s (cut c u) a := by
  rw [smooth_avg hs,smooth_avg hs]
  refine avg_le (finite_shift hu hs.le h b) (finite_shift hu hs.le h c) ?_
  intro v _
  exact clip_mono (u := fun _ ↦ u (a+s • v)) (z := 0) hb

theorem approx_decreasing (hu : Psh U u) (h : closedBall x r ⊆ U) (hr : 0 < r) :
    Antitone (fun j ↦ approx r u j x) := by
  intro i j hij
  have hm (k) := (closedBall_subset_closedBall (x := x) (radius_le hr.le k)).trans h
  exact (smooth_floor hu.upper (radius_pos hr j) (hm j)
    (neg_le_neg (Nat.cast_le.mpr hij))).trans
      (smooth_radius hu (radius_pos hr j) (radius_anti hr.le hij) (hm i) _)

theorem decreasing_approximation (hu : Psh U u) (ho : IsOpen U) (hx : x ∈ U) :
    ∃ V : Set (H n),IsOpen V ∧ x ∈ V ∧ V ⊆ U ∧
      ∃ G : ℕ → H n → ℝ,(∀ j,ContDiffOn ℝ ∞ (G j) V) ∧
        (∀ j,Psh V (Plane.ofReal (G j))) ∧ (∀ y ∈ V,Antitone (fun j ↦ G j y)) ∧
        EqOn (fun y ↦ ⨅ j,Plane.ofReal (G j) y) u V := by
  obtain ⟨r,hr,hs⟩ := small_balls (ho.mem_nhds hx)
  have hv := room_ball (s := r/2) (r := r/2) (t := r) x (by linarith)
  have hr' := half_pos hr
  have hg := approx_smooth (hu.mono hs) isOpen_ball (isCompact_closedBall _ _) hv hr'
  exact ⟨_,isOpen_ball,mem_ball_self hr',(hv.subset hr'.le).trans hs,approx (r/2) u,
    fun j ↦ (hg j).1,fun j ↦ (hg j).2,
    fun y hy ↦ approx_decreasing hu ((hv y hy).trans hs) hr',
    fun y hy ↦ approx_inf hu ((hv y hy).trans hs) hr'⟩

end ANNS.ChapterIII.Plurisubharmonic.Mollifier
