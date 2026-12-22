module

public import ANNS.ChapterIII.DiskTraceSheets

/-! # ANNS III.2.88. Local filled-in values of functions defined off a branch divisor. -/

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

def PS (f : H n → WithBot ℝ) (x : H n) :=
  ∃ D : Set (H n), IsOpen D ∧ x ∈ D ∧ Psh D f

theorem PS.upper (h : PS f x) : UpperSemicontinuousAt f x := by
  obtain ⟨D,ho,hx,hp⟩ := h
  intro a ha
  have hh := hp.upper x hx a ha
  rwa [ho.nhdsWithin_eq hx] at hh

theorem PS.add (hf : PS f x) (hg : PS g x) : PS (f+g) x := by
  obtain ⟨D,ho,hx,hp⟩ := hf
  obtain ⟨V,ho',hx',hp'⟩ := hg
  exact ⟨D ∩ V,ho.inter ho',⟨hx,hx'⟩,
    (hp.mono inter_subset_left).add (hp'.mono inter_subset_right) (ho.inter ho')⟩

theorem PS.max (hf : PS f x) (hg : PS g x) : PS (f ⊔ g) x := by
  obtain ⟨D,ho,hx,hp⟩ := hf
  obtain ⟨V,ho',hx',hp'⟩ := hg
  exact ⟨D ∩ V,ho.inter ho',⟨hx,hx'⟩,
    (hp.mono inter_subset_left).max (hp'.mono inter_subset_right) (ho.inter ho')⟩

theorem PS.scale_pos (hf : PS f x) (hc : 0 < c) : PS (scale c ∘ f) x := by
  obtain ⟨D,ho,hx,hp⟩ := hf
  exact ⟨D,ho,hx,hp.scale_pos hc ho⟩

theorem PS.pull {F : H m → H n} {y : H m} (hf : PS f (F y)) (h : AnalyticAt ℂ F y) :
    PS (f ∘ F) y := by
  obtain ⟨D,ho,hx,hp⟩ := hf
  obtain ⟨U,hu,hU,hy⟩ := _root_.mem_nhds_iff.mp
    (h.eventually_analyticAt.and (h.continuousAt.eventually (ho.eventually_mem hx)))
  exact ⟨U,hU,hy,proposition_2_83 hp ho hU (fun _ hz => (hu hz).1) (fun _ hz => (hu hz).2)⟩

theorem PS.congr (hf : PS f x) (e : f =ᶠ[𝓝 x] g) : PS g x := by
  obtain ⟨D,ho,hx,hp⟩ := hf
  obtain ⟨U,hu,hU,hy⟩ := _root_.mem_nhds_iff.mp ((ho.eventually_mem hx).and e)
  exact ⟨U,hU,hy,(hp.mono (fun _ hz => (hu hz).1)).congr hU (fun _ hz => (hu hz).2)⟩

theorem ps_const (x : H n) (c : WithBot ℝ) : PS (fun _ => c) x :=
  ⟨univ,isOpen_univ,mem_univ _,constant _ _⟩

def fill (U : Set (H n)) (f : H n → WithBot ℝ) := extension Uᶜ f

theorem fill_le {a : WithBot ℝ} (he : ∀ᶠ y in 𝓝 x, y ∈ U → f y ≤ a) : fill U f x ≤ a := by
  rw [fill,extension_reg]
  apply reg_le
  filter_upwards [he] with y hy
  by_cases h : y ∈ U
  · rw [cut_out (not_not.mpr h)]
    exact hy h
  rw [cut_in (show y ∈ Uᶜ from h)]
  exact bot_le

theorem fill_lower {a : WithBot ℝ} (hb : ∀ᶠ y in 𝓝 x, y ∈ U → f y ≤ c)
    (he : ∀ b : ℝ, (∀ᶠ y in 𝓝 x, y ∈ U → f y ≤ b) → a ≤ b) :
    a ≤ fill U f x := by
  rw [fill,extension_reg]
  have hh : BoundedAt (cut Uᶜ f) x := by
    refine ⟨c,?_⟩
    filter_upwards [hb] with y hy
    by_cases h : y ∈ U
    · rw [cut_out (not_not.mpr h)]
      exact hy h
    rw [cut_in (show y ∈ Uᶜ from h)]
    exact bot_le
  apply le_reg hh
  intro v hv
  cases v with
  | coe b =>
    apply he
    filter_upwards [hv] with y hy h
    rwa [cut_out (not_not.mpr h)] at hy
  | bot =>
    by_contra! h
    obtain ⟨b,rfl⟩ := WithBot.ne_bot_iff_exists.mp h.ne'
    apply (WithBot.coe_lt_coe.mpr (sub_one_lt b)).not_ge
    apply he
    filter_upwards [hv] with y hy h
    rw [cut_out (not_not.mpr h)] at hy
    exact hy.trans bot_le

theorem fill_psh (ho : IsOpen U) (hp : Psh U f) (hd : AnalyticAt ℂ d x)
    (hx : ∃ᶠ y in 𝓝 x, d y ≠ 0) (he : ∀ᶠ y in 𝓝 x, d y ≠ 0 → y ∈ U)
    (hb : ∀ᶠ y in 𝓝 x, y ∈ U → f y ≤ c) : PS (fill U f) x := by
  obtain ⟨W,hW,hwo,hw⟩ := _root_.mem_nhds_iff.mp hd.eventually_analyticAt
  have hs := log_psh (f := d) hwo fun _ h => hW h
  obtain ⟨b,hb'⟩ := bound_at (PS.upper ⟨W,hwo,hw,hs⟩)
  obtain ⟨V,hv,hc,hy,hi⟩ := (Atlas.plain n).connected_nhds
    ((hwo.eventually_mem hw).and (he.and (hb.and hb')))
  have hu : (Atlas.plain n).PshOn f (Uᶜ)ᶜ := by
    rw [compl_compl]
    exact fun _ h => ⟨U,ho,h,hp⟩
  let φ := (single ∘ d) + fun _ : H n => (↑(-b) : WithBot ℝ)
  have ha : (Atlas.plain n).PshOn φ V :=
    fun _ h => ⟨V,hv,h,(hs.mono (fun _ hz => (hi hz).1)).add (constant _ _) hv⟩
  have hz : ∀ y ∈ V, y ∈ Uᶜ → φ y = ⊥ := by
    intro z hv h
    have hh : d z = 0 := by_contra fun hn => h ((hi hv).2.1 hn)
    simp [φ,single,hh]
  have hn : Atlas.NontrivialComponents V φ := by
    obtain ⟨y,h,hV⟩ := (hx.and_eventually (hv.eventually_mem hy)).exists
    apply Atlas.nontrivial_of_connected hc.isPreconnected
    refine ⟨y,hV,?_⟩
    change single (d y) + (↑(-b) : WithBot ℝ) ≠ ⊥
    rw [single,ite_eq_right h,← WithBot.coe_add]
    exact WithBot.coe_ne_bot
  have ht : ∀ y ∈ V, φ y ≤ 0 := by
    intro z hz
    refine (add_le_add (hi hz).2.2.2 (le_refl (↑(-b) : WithBot ℝ))).trans_eq ?_
    rw [← WithBot.coe_add,add_neg_cancel]
    rfl
  have hk : ∀ y ∈ V, cut Uᶜ f y ≤ c := by
    intro z hz
    by_cases h : z ∈ U
    · rw [cut_out (not_not.mpr h)]
      exact (hi hz).2.2.1 h
    rw [cut_in (show z ∈ Uᶜ from h)]
    exact bot_le
  exact (envelope_psh ho.isClosed_compl hu hv ha hz ht hk).congr hv
    (envelope_eq ho.isClosed_compl hu hv ha hz hn ht hk) x hy

end ANNS.ChapterIII.DiskExtension

