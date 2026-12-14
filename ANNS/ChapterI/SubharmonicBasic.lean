module

public import Mathlib.Analysis.Complex.Harmonic.Poisson
public import Mathlib.Analysis.Complex.Harmonic.MeanValue
public import Mathlib.Topology.Semicontinuity.Basic
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.Average

/-! # ANNS §I.9 — subharmonicity with the value −∞ allowed
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Topology Metric
open scoped Classical

namespace ANNS.OneVariable

open InnerProductSpace MeasureTheory Real
open scoped Topology
variable {U : Set ℂ} {u : ℂ → WithBot ℝ} {v : ℂ → ℝ} {c z : ℂ} {r b : ℝ}

/-- Clip from below. The value at a pole is the floor. -/
def clip (b : ℝ) (u : ℂ → WithBot ℝ) (z : ℂ) : ℝ := max b ((u z).unbotD b)

theorem clip_bot (h : u z = ⊥) : clip b u z = b := by simp [clip,h]

theorem clip_coe {a : ℝ} (h : u z = a) : clip b u z = max b a := by simp [clip,h]

theorem floor_le (b : ℝ) (u : ℂ → WithBot ℝ) (z : ℂ) : b ≤ clip b u z :=
  le_max_left _ _

theorem le_clip (b : ℝ) (u : ℂ → WithBot ℝ) (z : ℂ) : u z ≤ (clip b u z : WithBot ℝ) := by
  cases h : u z with
  | bot => exact bot_le
  | coe a =>
    rw [clip_coe h]
    exact WithBot.coe_le_coe.mpr (le_max_right _ _)

theorem clip_le_iff {a : ℝ} : clip b u z ≤ a ↔ b ≤ a ∧ u z ≤ (a : WithBot ℝ) := by
  cases h : u z with
  | bot => simp [clip_bot h]
  | coe x => rw [clip_coe h,max_le_iff,WithBot.coe_le_coe]

theorem clip_lt_iff {a : ℝ} : clip b u z < a ↔ b < a ∧ u z < (a : WithBot ℝ) := by
  cases h : u z with
  | bot => simp [clip_bot h]
  | coe x => rw [clip_coe h,max_lt_iff,WithBot.coe_lt_coe]

theorem clip_mono {a : ℝ} (h : b ≤ a) : clip b u z ≤ clip a u z :=
  clip_le_iff.mpr ⟨h.trans (floor_le _ _ _),le_clip _ _ _⟩

theorem upper_clip (hu : UpperSemicontinuousOn u U) (b : ℝ) :
    UpperSemicontinuousOn (clip b u) U := by
  intro x hx a ha
  obtain ⟨hb,hx'⟩ := clip_lt_iff.mp ha
  filter_upwards [hu x hx _ hx'] with y hy using clip_lt_iff.mpr ⟨hb,hy⟩

/-- Upper semicontinuity and the local circle inequality, with the extended
integral specified by *all* its finite lower truncations. No nontriviality
assumption is imposed on a connected component. -/
structure SubharmonicOn (u : ℂ → WithBot ℝ) (U : Set ℂ) : Prop where
  upper : UpperSemicontinuousOn u U
  mean : ∀ c ∈ U, ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ b : ℝ,
    u c ≤ (↑(circleAverage (clip b u) c r : ℝ) : WithBot ℝ)

theorem bottom_subharmonic (U : Set ℂ) : SubharmonicOn (fun _ ↦ ⊥) U := by
  constructor
  · exact fun _ _ _ ha ↦ Eventually.of_forall fun _ ↦ ha
  · exact fun _ _ ↦ Eventually.of_forall fun _ _ ↦ bot_le

theorem SubharmonicOn.mono {V : Set ℂ} (hu : SubharmonicOn u U) (h : V ⊆ U) :
    SubharmonicOn u V := ⟨hu.upper.mono h,fun x hx ↦ hu.mean x (h hx)⟩

theorem small_discs {x : ℂ} (h : U ∈ 𝓝 x) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r ∧ closedBall x r ⊆ U := by
  obtain ⟨a,ha,hs⟩ := Metric.mem_nhds_iff.mp h
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds ha)] with r hr hr'
  exact ⟨hr,(closedBall_subset_ball hr').trans hs⟩

end ANNS.OneVariable
