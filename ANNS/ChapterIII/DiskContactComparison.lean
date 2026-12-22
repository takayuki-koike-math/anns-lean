module

public import ANNS.ChapterIII.DiskPeakInduction

/-! # ANNS III.2.88. Comparison with a lower semicontinuous function subject to an obstacle. -/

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

theorem comparison_strong (hk : IsCompact K) (hv : LowerSemicontinuousOn v K)
    (hu : Strong K u)
    (hh : ∀ z ∈ K, v z < u z → AnalyticSetAt K z ∧ ¬Contact K v z) :
    ∀ z ∈ K, u z ≤ v z := by
  intro y hy
  by_contra! h
  obtain ⟨x,hx,hm⟩ := (upper_difference hu.tests hv).exists_isMaxOn ⟨y,hy⟩ hk
  have ht : v x < u x := sub_pos.mp ((sub_pos.mpr h).trans_le (hm hy))
  obtain ⟨w,hw,he,hl⟩ := hu.lower x
  apply no_counter (u := w) hk hv (hh _ hx ht).1
  refine ⟨hx,by rwa [he],?_,⟨univ,univ_mem,hw.mono inter_subset_left⟩,?_⟩
  · apply Eventually.of_forall
    intro z hz hne
    have hm' : u z - v z ≤ u x - v x := hm hz
    linarith [hl z hne]
  · apply Eventually.of_forall
    intro z hz hlt
    apply (hh z hz _).2
    by_cases h : z = x
    · rwa [h]
    exact hlt.trans (hl _ h)

theorem uniform_gap (hk : IsCompact K) (hu : UpperSemicontinuousOn u K)
    (hh : LowerSemicontinuousOn h K) (hl : ∀ z ∈ K, u z < h z) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ z ∈ K, u z + δ < h z := by
  by_cases hne : K.Nonempty
  · obtain ⟨x,hx,hm⟩ := (hu.add hh.neg).exists_isMaxOn hne hk
    obtain ⟨δ,hp,hd⟩ := exists_between (sub_pos.mpr (hl _ hx))
    refine ⟨δ,hp,?_⟩
    intro z hz
    have h : u z + - h z ≤ u x + - h x := hm hz
    linarith
  exact ⟨1,zero_lt_one,fun z hz => (hne ⟨z,hz⟩).elim⟩

theorem add_square (hk : IsCompact K) (hu : Tests K u)
    (hh : LowerSemicontinuousOn h K) (hl : ∀ z ∈ K, u z < h z) :
    ∃ w : H n → ℝ, Strong K w ∧ ∀ z ∈ K, u z < w z ∧ w z < h z := by
  obtain ⟨δ,hδ,hd⟩ := uniform_gap hk hu.upper hh hl
  obtain ⟨C,hc⟩ := hk.bddAbove_image smooth_square.continuous.continuousOn
  let ε := δ / (|C| + 1)
  have he : 0 < ε := div_pos hδ (by positivity)
  refine ⟨_,(make_strong hu he).add (test_const _ ε),?_⟩
  intro z hz
  have hl' : square z ≤ |C| := (hc (mem_image_of_mem _ hz)).trans (le_abs_self C)
  have hs : ε * (|C|+1) = δ := div_mul_cancel₀ _ (by positivity)
  have hp : 0 ≤ square z := FubiniStudy.sq_nonneg _
  simp only [Pi.add_apply]
  constructor
  · linarith [mul_nonneg he.le hp]
  linarith [mul_le_mul_of_nonneg_left hl' he.le,hd _ hz]

theorem comparison (hk : IsCompact K) (hv : LowerSemicontinuousOn v K)
    (hu : Tests K u) (hh : LowerSemicontinuousOn h K) (hl : ∀ z ∈ K, u z < h z)
    (hn : ∀ z ∈ K, v z < h z → AnalyticSetAt K z ∧ ¬Contact K v z) :
    ∀ z ∈ K, u z < v z := by
  obtain ⟨w,hw,hs⟩ := add_square hk hu hh hl
  exact fun z hz => (hs z hz).1.trans_le
    (comparison_strong hk hv hw (fun p hp ht => hn p hp (ht.trans (hs p hp).2)) z hz)

end ANNS.ChapterIII.DiskExtension
