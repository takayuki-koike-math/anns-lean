module

public import ANNS.ChapterIII.DiskWeakInterpolation

/-! # ANNS III.2.88. A countable family of strict lower semicontinuous majorants. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2270000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.DiskExtension

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5600
open ANNS.ChapterIII ANNS.OneVariable ComplexTangent ComplexGeometry
open Plurisubharmonic Set Filter Function Metric
open scoped Topology ContDiff Classical
open Oka.Second
variable {n m k q : ℕ} {U V Z W K : Set (H n)} {x p : H n} {u v h : H n → ℝ}
    {c b t : ℝ}
open Parametrization Oka.FiniteMap
open Plurisubharmonic.Envelope Poles
variable {f g : H n → WithBot ℝ} {d : H n → ℂ}
open Plurisubharmonic.Strict AnalyticGeometry.Exhaustion
open scoped ComplexConjugate

def near_high (K : Set (H n)) (f : H n → WithBot ℝ) (r : ℝ) (j : ℕ) : Set (H n) :=
  {z | ∃ y ∈ K, (↑r : WithBot ℝ) ≤ f y ∧ dist z y < 1 / (j+1:ℝ)}

theorem high_open (K : Set (H n)) (f : H n → WithBot ℝ) (r : ℝ) (j : ℕ) :
    IsOpen (near_high K f r j) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro z ⟨y,hy,h,hd⟩
  filter_upwards [isOpen_ball.mem_nhds (mem_ball.mpr hd)] with w hw
  exact ⟨y,hy,h,mem_ball.mp hw⟩

def obstacle (K : Set (H n)) (f : H n → WithBot ℝ) (M r : ℝ) (j : ℕ) (z : H n) : ℝ :=
  if z ∈ near_high K f r j then max M r else r

theorem obstacle_lower (K : Set (H n)) (f : H n → WithBot ℝ) (M r : ℝ) (j : ℕ) :
    LowerSemicontinuousOn (obstacle K f M r j) K := by
  intro z _ b hb
  by_cases h : z ∈ near_high K f r j
  · rw [obstacle,ite_eq_left h] at hb
    filter_upwards [mem_nhdsWithin_of_mem_nhds ((high_open _ _ _ _).mem_nhds h)] with y hy
    rwa [obstacle,ite_eq_left hy]
  rw [obstacle,ite_eq_right h] at hb
  apply Eventually.of_forall
  intro y
  change b < obstacle K f M r j y
  unfold obstacle
  split_ifs
  · exact hb.trans_le (le_max_right _ _)
  exact hb

theorem obstacle_gt {M : ℝ} (hm : ∀ z ∈ K, f z < (M : WithBot ℝ))
    (r : ℝ) (j : ℕ) (hx : x ∈ K) :
    f x < (↑(obstacle K f M r j x) : WithBot ℝ) := by
  unfold obstacle
  split_ifs with h
  · exact (hm x hx).trans_le (WithBot.coe_le_coe.mpr (le_max_left _ _))
  exact lt_of_not_ge fun h' => h ⟨x,hx,h',by rw [dist_self]; positivity⟩

theorem obstacles (hk : IsCompact K) (hf : UpperSemicontinuousOn f K) :
    ∃ H : ℕ → H n → ℝ, (∀ j, LowerSemicontinuousOn (H j) K) ∧
      (∀ j, ∀ z ∈ K, f z < (H j z : WithBot ℝ)) ∧
      ∀ z ∈ K, ∀ a : ℝ, f z < (a : WithBot ℝ) → ∃ j, H j z < a := by
  obtain ⟨M,hM⟩ := upper_constant hk hf
  obtain ⟨s,hs⟩ := exists_surjective_nat (ℚ × ℕ)
  refine ⟨fun j => obstacle K f M (s j).1 (s j).2,
    fun _ => obstacle_lower _ _ _ _ _,fun _ _ hz => obstacle_gt hM _ _ hz,?_⟩
  intro z hz a ha
  obtain ⟨r,hr,hr'⟩ := rational_height ha
  obtain ⟨δ,hδ,hd⟩ := Metric.mem_nhds_iff.mp (eventually_nhdsWithin_iff.mp (hf z hz _ hr))
  obtain ⟨k,hk⟩ := exists_nat_one_div_lt hδ
  obtain ⟨j,hj⟩ := hs (r,k)
  have he : z ∉ near_high K f r k := by
    rintro ⟨w,hw,hg,h⟩
    rw [dist_comm] at h
    exact hg.not_gt ((hd (mem_ball.mpr (h.trans hk))) hw)
  refine ⟨j,?_⟩
  simpa only [hj,obstacle,ite_eq_right he] using hr'

end ANNS.ChapterIII.DiskExtension

