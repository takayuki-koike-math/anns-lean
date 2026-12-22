module

public import ANNS.ChapterIII.DiskBranchFamily

/-! # ANNS III.2.88. Transferring a strict local maximum to a plurisubharmonic test in the ambient space. -/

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

def StrictPeak (K : Set (H n)) (u v : H n → ℝ) (x : H n) : Prop :=
  ∀ᶠ z in 𝓝 x, z ∈ K → z ≠ x → u z - v z < u x - v x

def Contact (K : Set (H n)) (v : H n → ℝ) (x : H n) : Prop :=
  ∃ f : H n → WithBot ℝ, PS f x ∧ f x = (v x : WithBot ℝ) ∧
    ∀ᶠ z in 𝓝 x, z ∈ K → z ≠ x → f z < (v z : WithBot ℝ)

theorem scaled_lt {a : WithBot ℝ} (hc : 0 < c) {w : ℝ} :
    scale c a + (b : WithBot ℝ) < (w : WithBot ℝ) ↔ a < ((w - b) / c : ℝ) := by
  rw [← scale_lt hc]
  cases scale c a with
  | bot => simp
  | coe v => rw [← WithBot.coe_add,WithBot.coe_lt_coe,WithBot.coe_lt_coe,lt_sub_iff_add_lt]

namespace Pieces
variable {L : List (Piece n)}

theorem contact (hx : x ∈ K) (hs : single L x)
    (he : ∀ᶠ z in 𝓝 x, z ∈ K ↔ z ∈ support L)
    (hu : Tests U u) (hi : ∀ᶠ z in 𝓝 x, z ∈ K → z ∈ U)
    (hv : LowerSemicontinuousWithinAt v K x) (hm : StrictPeak K u v x)
    {b : ℝ} (hb : b < u x - v x)
    (hd : ∀ᶠ z in 𝓝 x, z ∈ K → ¬single L z → u z - v z ≤ b) :
    Contact K v x := by
  let N : ℝ := weight L
  have hn : (1:ℝ) ≤ N := by
    unfold N
    exact_mod_cast (show 1 ≤ weight L from positive (he.self_of_nhds.mp hx))
  have hp : 0 < N := zero_lt_one.trans_le hn
  let ε := (u x - v x - b) / (2 * N)
  have hε : 0 < ε := div_pos (sub_pos.mpr hb) (by positivity)
  have hε' : 2 * N * ε = u x - v x - b := mul_div_cancel₀ _ (by positivity)
  have hU : ∀ᶠ z in 𝓝 x, z ∈ support L → z ∈ U :=
    (he.and hi).mono fun _ h hz => h.2 (h.1.mpr hz)
  obtain ⟨hp',he'⟩ := sum_ps hs hu hU
  let a := v x - u x
  refine ⟨_,(hp'.scale_pos (inv_pos.mpr hp)).add (ps_const x (↑a)),?_,?_⟩
  · rw [Pi.add_apply,Function.comp_apply,he']
    change ((N⁻¹ * (N * u x) : ℝ) : WithBot ℝ) + (a : WithBot ℝ) = _
    rw [← WithBot.coe_add,inv_mul_cancel_left₀ hp.ne']
    exact congrArg (fun z : ℝ => (z : WithBot ℝ)) (show u x + a = v x by unfold a;ring)
  have hl := eventually_nhdsWithin_iff.mp (hv _ (sub_lt_self (v x) hε))
  filter_upwards [he,hm,hd,hl,sum_near hs hu hU (lt_add_of_pos_right _ hε)]
    with y hy hmy hdy hly hyt hyK hne
  rw [Pi.add_apply,Function.comp_apply,scaled_lt (inv_pos.mpr hp),div_inv_eq_mul]
  by_cases h : single L y
  · rw [hyt.2.2 h,WithBot.coe_lt_coe,mul_comm]
    exact mul_lt_mul_of_pos_right (by unfold a; linarith [hmy hyK hne]) hp
  refine (hyt.2.1 (hy.mp hyK)).trans_lt (WithBot.coe_lt_coe.mpr ?_)
  have h1 := mul_lt_mul_of_pos_left (hly hyK) hp
  have h2 := hdy hyK h
  change (N - 1) * (u x + ε) + u y < (v y - a) * N
  unfold a
  linarith [mul_nonneg (sub_nonneg.mpr hn) (sub_nonneg.mpr (hly hyK).le)]

end Pieces

end ANNS.ChapterIII.DiskExtension

