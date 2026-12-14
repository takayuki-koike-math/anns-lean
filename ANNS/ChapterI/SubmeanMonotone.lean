module

public import ANNS.ChapterI.SubmeanWeighted

/-! # Recovering an integrable representative from weighted lower truncations
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 200000
open Set Function Topology Filter
open scoped Classical

namespace ANNS.OneVariable

open InnerProductSpace MeasureTheory Real Metric
open scoped Topology
variable {U : Set ℂ} {u : ℂ → WithBot ℝ} {v : ℂ → ℝ} {c z w : ℂ} {r b R : ℝ}

open scoped ENNReal
variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

theorem decreasing_L1 {f : ℕ → α → ℝ} (hi : ∀ n,Integrable (f n) μ)
    (hm : ∀ᵐ x ∂μ,Antitone (fun n ↦ f n x)) (a : ℝ) (ha : ∀ n,a ≤ ∫ x,f n x ∂μ) :
    ∃ g : α → ℝ,Integrable g μ ∧ (∀ᵐ x ∂μ,Tendsto (fun n ↦ f n x) atTop (𝓝 (g x))) ∧
      a ≤ ∫ x,g x ∂μ := by
  let d := fun n x ↦ ENNReal.ofReal (f 0 x - f n x)
  let D := fun x ↦ ⨆ n,d n x
  have hd (n : ℕ) : AEMeasurable (d n) μ :=
    ((hi 0).sub (hi n)).aemeasurable.ennreal_ofReal
  have hD : AEMeasurable D μ := AEMeasurable.iSup hd
  have mono : ∀ᵐ x ∂μ,Monotone (fun n ↦ d n x) := by
    filter_upwards [hm] with x hx using fun _ _ h ↦
      ENNReal.ofReal_le_ofReal (sub_le_sub_left (hx h) _)
  have bound : ∫⁻ x,D x ∂μ ≤ ENNReal.ofReal ((∫ x,f 0 x ∂μ) - a) := by
    rw [show (∫⁻ x,D x ∂μ) = _ from lintegral_iSup' hd mono]
    refine iSup_le fun n ↦ ?_
    have hn : 0 ≤ᵐ[μ] f 0 - f n := by
      filter_upwards [hm] with x hx using sub_nonneg.mpr (hx (Nat.zero_le n))
    change (∫⁻ x, ENNReal.ofReal ((f 0 - f n) x) ∂μ) ≤ _
    rw [← ofReal_integral_eq_lintegral_ofReal ((hi 0).sub (hi n)) hn,integral_sub' (hi 0) (hi n)]
    exact ENNReal.ofReal_le_ofReal (sub_le_sub_left (ha n) _)
  have hfin := (bound.trans_lt ENNReal.ofReal_lt_top).ne
  have he := ae_lt_top' hD hfin
  have hg := (integrable_toReal_iff hD (he.mono fun _ h ↦ h.ne)).mpr hfin
  refine ⟨fun x ↦ f 0 x - (D x).toReal,(hi 0).sub hg,?_,?_⟩
  · filter_upwards [he,hm,mono] with x hx hm' mono'
    have e : Tendsto (fun n ↦ d n x) atTop (𝓝 (D x)) := tendsto_atTop_iSup mono'
    refine (tendsto_const_nhds.sub (ENNReal.tendsto_toReal hx.ne |>.comp e)).congr' ?_
    exact Eventually.of_forall fun n ↦ by
      simp only [Function.comp_apply,d,ENNReal.toReal_ofReal
        (sub_nonneg.mpr (hm' (Nat.zero_le n))),sub_sub_cancel]
  · rw [integral_sub (hi 0) hg,integral_toReal hD he]
    have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top bound
    rw [ENNReal.toReal_ofReal (sub_nonneg.mpr (ha 0))] at hh
    linarith

/-- An arbitrary value on the pole set, used only after the set is proved null. -/
def realPart (u : ℂ → WithBot ℝ) (x : ℂ) : ℝ := (u x).unbotD 0

theorem eventual_clip (hx : u z ≠ ⊥) :
    ∀ᶠ n : ℕ in atTop,clip (-(n:ℝ)) u z = realPart u z := by
  obtain ⟨a,ha⟩ := WithBot.ne_bot_iff_exists.mp hx
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (-a))] with n hn
  simp [realPart,clip,← ha,neg_le.mp hn]

theorem remove_floor {T : α → ℂ} {p : α → ℝ}
    (hp : ∀ᵐ x ∂μ,0 < p x)
    (hi : ∀ n : ℕ,Integrable (fun x ↦ p x * clip (-(n:ℝ)) u (T x)) μ)
    (a : ℝ) (ha : ∀ n : ℕ,a ≤ ∫ x,p x * clip (-(n:ℝ)) u (T x) ∂μ) :
    (∀ᵐ x ∂μ,u (T x) ≠ ⊥) ∧ Integrable (fun x ↦ p x * realPart u (T x)) μ ∧
      a ≤ ∫ x,p x * realPart u (T x) ∂μ := by
  have h : ∀ᵐ x ∂μ,Antitone (fun n : ℕ ↦ p x * clip (-(n:ℝ)) u (T x)) := by
    filter_upwards [hp] with x hx using fun _ _ e ↦
      mul_le_mul_of_nonneg_left (clip_mono (neg_le_neg (Nat.cast_le.mpr e))) hx.le
  obtain ⟨g,hg,he,hg'⟩ := decreasing_L1 hi h a ha
  have hn : ∀ᵐ x ∂μ,u (T x) ≠ ⊥ := by
    filter_upwards [hp,he] with x hx ht
    intro hb
    have e := (ht.eventually (lt_mem_nhds (sub_one_lt (g x)))).and
      (tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop ((1-g x) / p x)))
    obtain ⟨n,h1,h2⟩ := e.exists
    rw [clip_bot hb] at h1
    linarith [(div_lt_iff₀ hx).mp h2]
  have eq : g =ᵐ[μ] fun x ↦ p x * realPart u (T x) := by
    filter_upwards [hn,he] with x hx ht
    apply tendsto_nhds_unique ht
    apply tendsto_const_nhds.congr'
    filter_upwards [eventual_clip hx] with n hn
    rw [hn]
  exact ⟨hn,hg.congr eq,hg'.trans_eq (integral_congr_ae eq)⟩

end ANNS.OneVariable
