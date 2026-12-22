module

public import ANNS.ChapterIII.DiskPolePerturbation

/-! # ANNS III.2.88. Strict peaks avoiding contact with ambient germs. -/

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

theorem upper_difference (hu : Tests K u) (hv : LowerSemicontinuousOn v K) :
    UpperSemicontinuousOn (u - v) K := by
  rw [sub_eq_add_neg]
  exact hu.upper.add hv.neg

theorem uniform_drop (hk : IsCompact K) (hu : UpperSemicontinuousOn u K)
    (hb : 0 < b) (hl : ∀ z ∈ K, u z < b) :
    ∃ c, 0 < c ∧ c < b ∧ ∀ z ∈ K, u z ≤ c := by
  by_cases h : K.Nonempty
  · obtain ⟨z,hz,hm⟩ := hu.exists_isMaxOn h hk
    obtain ⟨c,hc,hc'⟩ := exists_between (max_lt hb (hl z hz))
    exact ⟨c,(le_max_left _ _).trans_lt hc,hc',fun _ hy =>
      (hm hy).trans ((le_max_right _ _).trans hc.le)⟩
  exact ⟨b/2,half_pos hb,half_lt_self hb,fun z hz => (h ⟨z,hz⟩).elim⟩

structure Counter (K : Set (H n)) (v u : H n → ℝ) (x : H n) : Prop where
  mem : x ∈ K
  high : v x < u x
  peak : StrictPeak K u v x
  strong : ∃ U ∈ 𝓝 x, Strong (K ∩ U) u
  avoid : ∀ᶠ z in 𝓝 x, z ∈ K → v z < u z → ¬Contact K v z

namespace Counter

theorem nearby (Hc : Counter K v u x) (hv : LowerSemicontinuousOn v K)
    {L : List (Piece n)} (hs : Pieces.single L x)
    (he : ∀ᶠ z in 𝓝 x, z ∈ K ↔ z ∈ Pieces.support L)
    (hb : b < u x - v x) :
    ∃ᶠ z in 𝓝 x, z ∈ K ∧ ¬Pieces.single L z ∧ b < u z - v z := by
  obtain ⟨U,hU,h⟩ := Hc.strong
  by_contra! hn
  apply Hc.avoid.self_of_nhds Hc.mem Hc.high
  apply Pieces.contact Hc.mem hs he h.tests _ (hv _ Hc.mem) Hc.peak hb
  · filter_upwards [hn] with z hz hzK hnz using hz hzK hnz
  · filter_upwards [hU] with z hz hzK using ⟨hzK,hz⟩

end Counter

end ANNS.ChapterIII.DiskExtension
