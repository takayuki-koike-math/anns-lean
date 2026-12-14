module

public import ANNS.ChapterI.SmoothingChartData

/-! # I.8.12. A local chart modification through maps in a prescribed open graph neighborhood. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
open Set Function TopologicalSpace Filter Topology
open scoped ContDiff Manifold

namespace ANNS.RelativeSmoothing

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {M N : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [SigmaCompactSpace M] [T2Space M]
    [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ,F) ∞ N]

local notation "J" => 𝓘(ℝ,E)
local notation "L" => 𝓘(ℝ,F)
local notation "C₀" => chartAt F

variable {f : M → N} {S : Set M} {p : M} (a : N) (b : SmoothBumpFunction 𝓘(ℝ,E) p)

variable (f : M → N) (k : M → F)

def moved (t : unitInterval) (x : M) : F :=
  C₀ a (f x) + ((t : ℝ) * b x) • (k x - localized a b f x)

open Classical in
def shift (z : unitInterval × M) : N :=
  if f z.2 ∈ (C₀ a).source then (C₀ a).symm (moved a b f k z.1 z.2) else f z.2

omit [IsManifold 𝓘(ℝ,F) ∞ N] [SigmaCompactSpace M]

omit [T2Space M] [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem shift_off (t : unitInterval) {x : M}
    (h : t=0 ∨ x ∉ tsupport b ∨ k x=localized a b f x) :
    shift a b f k (t,x)=f x := by
  have hm : moved a b f k t x=C₀ a (f x) := by
    rcases h with rfl|hx|hx
    · simp [moved]
    · have hb : b x=0 := not_not.mp fun h ↦ hx (subset_tsupport b h)
      simp [moved,hb]
    · simp [moved,hx]
  unfold shift
  split
  · rw [hm]
    exact (C₀ a).left_inv (by assumption)
  rfl

variable {f k} {G : Set (M × N)}
    (hf : Continuous f) (he : MapsTo f (tsupport b) (chartAt F a).source)
    (hk : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,F) ∞ k)

omit [T2Space M] [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem shift_control (hg : ∀ x,(x,f x) ∈ G)
    {ε : ℝ} (hε : ∀ x ∈ tsupport b,∀ w : F,‖w‖ < ε →
      C₀ a (f x)+w ∈ (C₀ a).target ∧ (x,(C₀ a).symm (C₀ a (f x)+w)) ∈ G)
    (hc : ∀ x,‖k x-localized a b f x‖ < ε) (he : MapsTo f (tsupport b) (C₀ a).source)
    (t : unitInterval) (x : M) :
    (x,shift a b f k (t,x)) ∈ G ∧ (x ∈ tsupport b → moved a b f k t x ∈ (C₀ a).target) := by
  by_cases hx : x ∈ tsupport b
  · have hl : (t : ℝ) * b x ≤ 1 := (mul_le_of_le_one_left b.nonneg t.property.2).trans b.le_one
    have hw : ‖((t : ℝ) * b x) • (k x-localized a b f x)‖ < ε := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg t.property.1 b.nonneg)]
      exact (mul_le_of_le_one_left (norm_nonneg _) hl).trans_lt (hc x)
    obtain ⟨h₁,h₂⟩ := hε x hx _ hw
    simp only [shift,ite_eq_left (he hx)]
    exact ⟨h₂,fun _ ↦ h₁⟩
  rw [shift_off a b f k t (.inr (.inl hx))]
  exact ⟨hg x,fun h ↦ (hx h).elim⟩

include hf hk he in
theorem shift_continuous (ht : ∀ t x,x ∈ tsupport b → moved a b f k t x ∈ (C₀ a).target) :
    Continuous (shift a b f k) := by
  apply continuous_iff_continuousAt.mpr
  rintro ⟨t,x⟩
  by_cases hx : x ∈ tsupport b
  · have hs : f x ∈ (C₀ a).source := he hx
    have hc : ContinuousAt (fun z : unitInterval × M ↦ moved a b f k z.1 z.2) (t,x) := by
      have h₁ : ContinuousAt (C₀ a ∘ f) x := ((C₀ a).continuousAt hs).comp hf.continuousAt
      have h₂ := hk.continuous.sub (localized_continuous a b hf he)
      exact (h₁.comp (continuous_snd.continuousAt (x:=(t,x)))).add
        (((continuous_subtypeVal.comp continuous_fst).mul (b.continuous.comp continuous_snd)).continuousAt.smul
          (h₂.comp continuous_snd).continuousAt)
    have hd : ContinuousAt (fun z : unitInterval × M ↦ (C₀ a).symm (moved a b f k z.1 z.2)) (t,x) :=
      Tendsto.comp ((C₀ a).symm.continuousAt (ht t x hx)) hc
    apply hd.congr
    filter_upwards [((hf.comp continuous_snd).continuousAt (x:=(t,x))).preimage_mem_nhds
      ((C₀ a).open_source.mem_nhds hs)] with z hz
    simp only [shift,ite_eq_left (show f z.2 ∈ (C₀ a).source from hz)]
  apply (hf.comp continuous_snd).continuousAt.congr
  filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds
    ((isClosed_tsupport b).isOpen_compl.mem_nhds hx)] with z hz
  exact (shift_off a b f k z.1 (.inr (.inl hz))).symm

end ANNS.RelativeSmoothing
