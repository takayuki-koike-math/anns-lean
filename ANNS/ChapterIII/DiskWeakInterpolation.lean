module

public import ANNS.ChapterIII.DiskPerronInterpolation

/-! # ANNS III.2.88. Interpolation for extended real functions on a compact local model. -/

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

structure Weak (K : Set (H n)) (f : H n → WithBot ℝ) : Prop where
  upper : UpperSemicontinuousOn f K
  trunc : ∀ c, Tests K (cut c f)

theorem Weak.mono (hf : Weak K f) (hi : V ⊆ K) : Weak V f :=
  ⟨hf.upper.mono hi,fun c => (hf.trunc c).mono hi⟩

theorem upper_constant (hk : IsCompact K) (hf : UpperSemicontinuousOn f K) :
    ∃ M : ℝ, ∀ z ∈ K, f z < (M : WithBot ℝ) := by
  obtain ⟨M,hM⟩ := (upper_cut hf 0).bddAbove_of_isCompact hk
  refine ⟨M+1,fun z hz => (cut_order 0 f z).2.trans_lt (WithBot.coe_lt_coe.mpr ?_)⟩
  exact (hM (mem_image_of_mem _ hz)).trans_lt (lt_add_one _)

theorem weak_interpolate {r : ℝ} (hk : IsCompact K) (hh : LowerSemicontinuousOn h K)
    (hf : Weak K f) (hl : ∀ z ∈ K, f z < (h z : WithBot ℝ))
    (hc : ∀ z ∈ K, distanceSq p z ≤ r)
    (ha : ∀ z ∈ K, distanceSq p z < r → AnalyticSetAt K z) :
    ∃ v, Allowed K h v ∧ ∀ z ∈ K, f z < (v z : WithBot ℝ) := by
  obtain ⟨a,ha'⟩ := hh.bddBelow_of_isCompact hk
  have he : ∀ z ∈ K, cut (a-1) f z < h z := fun z hz => cut_lt.mpr
    ⟨(sub_lt_self _ zero_lt_one).trans_le (ha' (mem_image_of_mem _ hz)),hl z hz⟩
  obtain ⟨v,hv,hv'⟩ := interpolate hk hh (hf.trunc _) he hc ha
  exact ⟨v,hv,fun z hz => (cut_lt.mp (hv' z hz)).2⟩

theorem rational_height {a : WithBot ℝ} (hb : a < (b : WithBot ℝ)) :
    ∃ r : ℚ, a < (↑(r : ℝ) : WithBot ℝ) ∧ (r:ℝ) < b := by
  cases a with
  | bot =>
    obtain ⟨r,hr⟩ := exists_rat_lt b
    exact ⟨r,WithBot.bot_lt_coe _,hr⟩
  | coe a =>
    obtain ⟨r,hr,hr'⟩ := exists_rat_btwn (WithBot.coe_lt_coe.mp hb)
    exact ⟨r,WithBot.coe_lt_coe.mpr hr,hr'⟩

end ANNS.ChapterIII.DiskExtension
