module

public import Oka.Runge
public import Oka.Split

/-! A holomorphic logarithm near a convex compactum, via small ratios along a contraction. -/

@[expose] public section
noncomputable section
open Set Filter
open scoped Topology ContDiff Classical
namespace Oka.Cartan
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
open Metric Complex
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]


variable {K A B : Set V} {f : V → ℂ}

theorem log_near (hk : IsCompact K) (hc : Convex ℝ K)
    (hf : AnalyticOnNhd ℂ f K) (hn : ∀ x ∈ K, f x ≠ 0) :
    ∃ g : V → ℂ, AnalyticOnNhd ℂ g K ∧ ∀ x ∈ K, ∀ᶠ y in 𝓝 x, exp (g y) = f y := by
  rcases K.eq_empty_or_nonempty with rfl|⟨p,hp⟩
  · exact ⟨fun _ => 0,analyticOnNhd_const,by simp⟩
  let a := fun (t : ℝ) (x : V) => f (dilate p t x)
  let J := Icc (0:ℝ) 1
  have ha (t : ℝ) (ht : t ∈ J) (x : V) (hx : x ∈ K) : AnalyticAt ℂ (a t) x :=
    (hf _ (dilate_mem hc hp ht hx)).comp_of_eq (f := dilate p t)
      (analyticAt_const.add (analyticAt_const.smul (analyticAt_id.sub analyticAt_const))) rfl
  have he (t : ℝ) (ht : t ∈ J) (x : V) (hx : x ∈ K) : a t x ≠ 0 :=
    hn _ (dilate_mem hc hp ht hx)
  let P := fun s t : ℝ => ∃ b : V → ℂ, AnalyticOnNhd ℂ b K ∧
    ∀ x ∈ K, ∀ᶠ y in 𝓝 x, exp (b y) * a s y = a t y
  have ho (s : ℝ) (hs : s ∈ J) : ∀ᶠ t in 𝓝[J] s, P s t := by
    have hl : ∀ᶠ t in 𝓝 s, ∀ x ∈ K, a t x / a s x ∈ slitPlane := by
      apply tube hk
      intro x hx
      have h : ContinuousAt (fun q : ℝ × V => a q.1 q.2) (s,x) :=
        (hf _ (dilate_mem hc hp hs hx)).continuousAt.comp_of_eq
          ((dilate_cont p).comp ( (continuous_ofReal.comp continuous_fst).prodMk
            continuous_snd)).continuousAt rfl
      have h' : ContinuousAt (fun q : ℝ × V => a s q.2) (s,x) :=
        ContinuousAt.comp (g := a s) (f := Prod.snd) (ha s hs x hx).continuousAt continuous_snd.continuousAt
      exact (h.div h' (he s hs x hx)).eventually (isOpen_slitPlane.mem_nhds
        (show a s x / a s x ∈ slitPlane by rw [div_self (he s hs x hx)]; exact one_mem_slitPlane))
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds hl] with t ht h
    let u := fun x => a t x / a s x
    have hu (x : V) (hx : x ∈ K) : AnalyticAt ℂ u x :=
      (ha t ht x hx).div (ha s hs x hx) (he s hs x hx)
    refine ⟨fun x => log (u x),fun x hx => (hu x hx).clog (h x hx),fun x hx => ?_⟩
    filter_upwards [(hu x hx).continuousAt.eventually_ne (slitPlane_ne_zero (h x hx)),
      (ha s hs x hx).continuousAt.eventually_ne (he s hs x hx)] with y hy hz
    rw [exp_log hy]
    exact div_mul_cancel₀ _ hz
  have htr : ∀ s t u, s ∈ J → t ∈ J → u ∈ J → P s t → P t u → P s u := by
    rintro s t u _ _ _ ⟨b,hb,eb⟩ ⟨c,hc',ec⟩
    refine ⟨fun y => c y + b y,hc'.add hb,fun x hx => ?_⟩
    filter_upwards [eb x hx,ec x hx] with y hy hy'
    rw [exp_add,mul_assoc,hy,hy']
  have hsym : ∀ s t, s ∈ J → t ∈ J → P s t → P t s := by
    rintro s t _ _ ⟨b,hb,eb⟩
    refine ⟨fun y => -b y,hb.neg,fun x hx => ?_⟩
    filter_upwards [eb x hx] with y hy
    rw [exp_neg,← hy,inv_mul_cancel_left₀ (exp_ne_zero _)]
  obtain ⟨b,hb,eb⟩ := isPreconnected_Icc.induction₂ P ho htr hsym
    (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
  refine ⟨fun y => b y + log (f p),hb.add analyticOnNhd_const,fun x hx => ?_⟩
  filter_upwards [eb x hx] with y hy
  rw [exp_add,exp_log (hn p hp)]
  simpa [a] using hy

theorem split_unit (hk : IsCompact (A ∩ B)) (hc : Convex ℝ (A ∩ B)) (hs : Splits A B)
    (hf : AnalyticOnNhd ℂ f (A ∩ B)) (hn : ∀ x ∈ A ∩ B, f x ≠ 0) :
    ∃ g h : V → ℂ, AnalyticOnNhd ℂ g A ∧ AnalyticOnNhd ℂ h B ∧
      (∀ x, g x ≠ 0) ∧ (∀ x, h x ≠ 0) ∧ ∀ x ∈ A ∩ B, ∀ᶠ y in 𝓝 x, f y * h y = g y := by
  obtain ⟨u,hu,he⟩ := log_near hk hc hf hn
  obtain ⟨b,c,hb,hc',hs'⟩ := hs u hu
  refine ⟨exp ∘ b,exp ∘ c,fun x hx => (hb _ hx).cexp,fun x hx => (hc' _ hx).cexp,
    fun _ => exp_ne_zero _,fun _ => exp_ne_zero _,fun x hx => ?_⟩
  filter_upwards [he x hx,hs' x hx] with y hy hy'
  rw [← hy,hy',Function.comp_apply,Function.comp_apply,← exp_add,sub_add_cancel]

end Oka.Cartan
