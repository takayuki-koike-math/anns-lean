module

public import ANNS.ChapterIII.DiskSeparateSheets
public import ANNS.ChapterIII.DiskTraceContact

/-! # ANNS III.2.88. Strict decrease of the total degree off the simultaneous pole locus. -/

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
open Atlas.Removal
variable {f g : H n → WithBot ℝ} {d : H n → ℂ}
namespace Pieces
variable {L M : List (Piece n)} {P : Piece n}

theorem near_analytic (ha : AnalyticSetAt Z x) :
    ∀ᶠ z in 𝓝 x, AnalyticSetAt Z z := by
  obtain ⟨q,s,hs,he⟩ := ha
  filter_upwards [eventually_all.mpr (fun i => (hs i).eventually_analyticAt),
    he.eventually_nhds] with z hz hz'
  exact ⟨_,s,hz,hz'⟩

theorem one_step (hs : P.Single x) :
    ∀ᶠ z in 𝓝 x, ∃ M : List (Piece n), single M z ∧
      (∀ᶠ w in 𝓝 z, w ∈ P.Z ↔ w ∈ support M) ∧
      weight M ≤ P.q ∧ (¬P.Single z → weight M < P.q) := by
  filter_upwards [hs.projection.continuousAt.eventually (P.data.base.eventually_mem hs.base),
    near_analytic hs.analytic] with z hz ha
  by_cases hm : z ∈ P.Z
  · by_cases h : P.Single z
    · refine ⟨[P],⟨h,trivial⟩,?_,le_rfl,fun hn => (hn h).elim⟩
      simp [support]
    obtain ⟨Q,hQ,hq,he⟩ := Piece.smaller hm hz h
    refine ⟨[Q],⟨hQ,trivial⟩,?_,hq.le,fun _ => hq⟩
    simpa only [support,union_empty] using he
  refine ⟨[],trivial,?_,Nat.zero_le _,fun _ => P.pos⟩
  filter_upwards [Oka.Third.analytic_away ha hm] with w hw
  simp [hw,support]

theorem reduce_near (hs : single L x) :
    ∀ᶠ z in 𝓝 x, ∃ M : List (Piece n), single M z ∧
      (∀ᶠ w in 𝓝 z, w ∈ support L ↔ w ∈ support M) ∧
      weight M ≤ weight L ∧ (¬single L z → weight M < weight L) := by
  induction L with
  | nil =>
    exact Eventually.of_forall fun _ => ⟨[],trivial,Eventually.of_forall (fun _ => Iff.rfl),
      le_rfl,fun hn => (hn trivial).elim⟩
  | cons P L ih =>
    filter_upwards [one_step hs.1,ih hs.2] with z h h'
    obtain ⟨M,hm,he,hw,hd⟩ := h
    obtain ⟨N,hn,he',hw',hd'⟩ := h'
    refine ⟨M ++ N,single_append.mpr ⟨hm,hn⟩,?_,?_,?_⟩
    · filter_upwards [he,he'] with w h₁ h₂
      rw [support_append,support]
      exact or_congr h₁ h₂
    · rw [weight_append,weight]
      exact Nat.add_le_add hw hw'
    · intro hbad
      rw [weight_append,weight]
      by_cases h : P.Single z
      · exact Nat.add_lt_add_of_le_of_lt hw (hd' fun hh => hbad ⟨h,hh⟩)
      exact Nat.add_lt_add_of_lt_of_le (hd h) hw'

theorem reduce_off (hs : single L x)
    (he : ∀ᶠ z in 𝓝 x, z ∈ K ↔ z ∈ support L) :
    ∀ᶠ z in 𝓝 x, ¬single L z →
      ∃ M : List (Piece n), single M z ∧ weight M < weight L ∧
        ∀ᶠ w in 𝓝 z, w ∈ K ↔ w ∈ support M := by
  filter_upwards [reduce_near hs,he.eventually_nhds] with z hz hz' hn
  obtain ⟨M,hm,he,_,hd⟩ := hz
  exact ⟨M,hm,hd hn,(hz'.and he).mono fun _ h => h.1.trans h.2⟩

end Pieces

end ANNS.ChapterIII.DiskExtension
