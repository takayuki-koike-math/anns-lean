module

public import ANNS.ChapterIII.DiskMovePeak

/-! # ANNS III.2.88. Induction on the sum of the generic local sheet numbers. -/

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

namespace Pieces
variable {L : List (Piece n)}

theorem descend (hk : IsCompact K) (hv : LowerSemicontinuousOn v K)
    (hs : single L x) (he : ∀ᶠ z in 𝓝 x, z ∈ K ↔ z ∈ support L) (hc : Counter K v u x) :
    ∃ (M : List (Piece n)) (p : H n) (w : H n → ℝ), weight M < weight L ∧
      single M p ∧ (∀ᶠ z in 𝓝 p, z ∈ K ↔ z ∈ support M) ∧ Counter K v w p := by
  obtain ⟨f,hf,hp⟩ := common_pole hs
  have hf0 : f x < 0 := by
    rw [hp.self_of_nhds.mpr hs]
    exact WithBot.bot_lt_coe (0:ℝ)
  have hn := hf.upper _ hf0
  obtain ⟨D,hD,hxD,hps⟩ := hf
  obtain ⟨V,hV,hv'⟩ := hc.strong
  obtain ⟨U,hi,ho,hx⟩ := _root_.mem_nhds_iff.mp ((hD.eventually_mem hxD).and
    ((eventually_mem_set.mpr hV).and (hn.and (hp.and (hc.avoid.and
      (hc.peak.and (reduce_off hs he)))))))
  obtain ⟨r,hr,hr'⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (ho.mem_nhds hx)
  obtain ⟨p,hpr,hnp,w,hw⟩ := local_step hk hc hv hs he hr ho hr'
    (hps.mono fun z hz => (hi hz).1) (fun _ hz => (hi hz).2.2.1.le)
    (fun _ hz => (hi hz).2.2.2.1)
    (hv'.mono (inter_subset_inter_right _ fun _ hz => (hi hz).2.1))
    (fun _ hz => (hi hz.2).2.2.2.2.1 hz.1)
    (fun _ hz => (hi hz.2).2.2.2.2.2.1 hz.1)
  obtain ⟨M,hM,hlt,he'⟩ := (hi (hr' (ball_subset_closedBall hpr))).2.2.2.2.2.2 hnp
  exact ⟨M,p,w,hlt,hM,he',hw⟩

theorem no_counter (hk : IsCompact K) (hv : LowerSemicontinuousOn v K)
    (hs : single L x) (he : ∀ᶠ z in 𝓝 x, z ∈ K ↔ z ∈ support L) (hc : Counter K v u x) :
    False := by
  generalize h : weight L = d
  induction d using Nat.strong_induction_on generalizing L x u with
  | ind _ ih =>
    obtain ⟨M,p,w,hlt,hm,he',hw⟩ := descend hk hv hs he hc
    exact ih _ (hlt.trans_eq h) hm he' hw rfl

end Pieces

theorem no_counter (hk : IsCompact K) (hv : LowerSemicontinuousOn v K)
    (ha : AnalyticSetAt K x) (hc : Counter K v u x) : False := by
  obtain ⟨L,hs,he⟩ := Pieces.exists_family ha
  exact Pieces.no_counter hk hv hs he hc

end ANNS.ChapterIII.DiskExtension

