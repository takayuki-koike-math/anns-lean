module

public import ANNS.ChapterIII.DiskBranchRemoval

/-! # ANNS III.2.88. The upper extension of the trace at a fibre supported at a single point. -/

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

theorem fill_local (ho : IsOpen U) (hV : IsOpen V) (hxv : x ∈ V)
    (hp : Psh (U ∩ V) f) (hd : AnalyticAt ℂ d x)
    (hx : ∃ᶠ y in 𝓝 x, d y ≠ 0) (he : ∀ᶠ y in 𝓝 x, d y ≠ 0 → y ∈ U)
    (hb : ∀ᶠ y in 𝓝 x, y ∈ U → f y ≤ c) : PS (fill U f) x := by
  apply (fill_psh (ho.inter hV) hp hd hx
    ((he.and (hV.eventually_mem hxv)).mono fun _ h hn => ⟨h.1 hn,h.2⟩)
    (hb.mono fun _ h hy => h hy.1)).congr
  filter_upwards [hV.eventually_mem hxv] with y hy
  simp only [fill,extension,compl_compl]
  rw [nhdsWithin_inter_of_mem' (mem_nhdsWithin_of_mem_nhds (hV.mem_nhds hy))]

theorem fill_le_real (he : ∀ b : ℝ, c < b → ∀ᶠ y in 𝓝 x, y ∈ U → f y ≤ b) :
    fill U f x ≤ c := by
  by_contra! h
  obtain ⟨b,hb⟩ := WithBot.ne_bot_iff_exists.mp (ne_bot_of_gt h)
  have hc : c < b := WithBot.coe_lt_coe.mp (h.trans_eq hb.symm)
  obtain ⟨a,ha,ha'⟩ := exists_between hc
  exact (WithBot.coe_lt_coe.mpr ha').not_ge (hb.le.trans (fill_le (he a ha)))

namespace Piece
variable {P : Piece n} {y : P.Base}

def total (P : Piece n) (u : H n → ℝ) : H n → WithBot ℝ :=
  fill P.regular (Plane.ofReal (P.trace u)) ∘ P.π

theorem Single.control (hx : P.Single x) (hu : Tests U u)
    (hi : ∀ᶠ z in 𝓝 x, z ∈ P.Z → z ∈ U) (hc : u x < c) :
    ∀ᶠ w in 𝓝 (P.π x), ∀ z ∈ P.fiber w, z ∈ U ∧ u z ≤ c := by
  have h := eventually_nhdsWithin_iff.mp (hu.upper x (hi.self_of_nhds hx.mem) c hc)
  filter_upwards [hx.small (hi.and h)] with w hw z hz
  have hz' := (hw z hz).1 hz.1
  exact ⟨hz',((hw z hz).2 hz').le⟩

theorem Single.bounded (hx : P.Single x) (hu : Tests U u)
    (hi : ∀ᶠ z in 𝓝 x, z ∈ P.Z → z ∈ U) (hc : u x < c) :
    ∀ᶠ w in 𝓝 (P.π x), w ∈ P.regular →
      Plane.ofReal (P.trace u) w ≤ ((P.q * c : ℝ) : WithBot ℝ) :=
  (hx.control hu hi hc).mono fun _ h hw =>
    WithBot.coe_le_coe.mpr (trace_le hw fun z hz => (h z hz).2)

theorem Single.total_ps (hx : P.Single x) (hu : Tests U u)
    (hi : ∀ᶠ z in 𝓝 x, z ∈ P.Z → z ∈ U) : PS (P.total u) x := by
  obtain ⟨V,hv,hvo,hxv⟩ := _root_.mem_nhds_iff.mp (hx.control hu hi (lt_add_one _))
  have hp : Psh (P.regular ∩ V) (Plane.ofReal (P.trace u)) :=
    regular_trace hu (P.regular_open.inter hvo) inter_subset_left
      (fun _ h _ hz => (hv h.2 _ hz).1)
  exact (fill_local P.regular_open hvo hxv hp (P.data.analytic _ hx.base)
    ((P.dense _ hx.base).mono fun _ h => h.2)
    ((P.data.base.eventually_mem hx.base).mono fun _ h hn => ⟨h,hn⟩)
    (hx.bounded hu hi (lt_add_one _))).pull hx.projection

theorem Single.total_eq (hx : P.Single x) (hu : Tests U u)
    (hi : ∀ᶠ z in 𝓝 x, z ∈ P.Z → z ∈ U) :
    P.total u x = ((P.q * u x : ℝ) : WithBot ℝ) := by
  apply le_antisymm
  · apply fill_le_real
    intro b hb
    have hp : (0 : ℝ) < P.q := by exact_mod_cast P.pos
    have hc : u x < b / P.q := (lt_div_iff₀' hp).mpr hb
    have he := hx.bounded hu hi hc
    rwa [mul_div_cancel₀ _ hp.ne'] at he
  apply fill_lower (hx.bounded hu hi (lt_add_one _))
  intro b hb
  exact WithBot.coe_le_coe.mpr (hx.lower hu hi
    (hb.mono fun _ h hz => WithBot.coe_le_coe.mp (h hz)))

end Piece

end ANNS.ChapterIII.DiskExtension
