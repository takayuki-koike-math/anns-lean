module

public import Oka.Jump

/-! Additive splitting on two compact pieces meeting in a real coordinate slice. -/

@[expose] public section
noncomputable section
open Set Filter
open scoped Topology ContDiff Classical
namespace Oka.Cartan
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
open Metric Complex
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]


variable {z f : V → ℂ} {e p : V} {a b : ℝ} {K A B : Set V}

def Splits (A B : Set V) : Prop :=
  ∀ f : V → ℂ, AnalyticOnNhd ℂ f (A ∩ B) →
    ∃ g h : V → ℂ, AnalyticOnNhd ℂ g A ∧ AnalyticOnNhd ℂ h B ∧
      ∀ p ∈ A ∩ B, ∀ᶠ x in 𝓝 p, f x = g x - h x

theorem upper_hol (hab : a ≤ b) (hz : AnalyticAt ℂ z p) (h : Across e z f a b p)
    (hpos : 0 ≤ (z p).im)
    (hc : (z p).im = 0 → AnalyticAt ℂ f p ∧ (z p).re ∈ Ioo a b) :
    AnalyticAt ℂ (upper e z f a b) p := by
  rcases hpos.eq_or_lt with h0|hp
  · obtain ⟨hf,ha,hb⟩ := hc h0.symm
    apply ((trace_hol hab hz h hf ha hb).add (hf.mul
      (show AnalyticAt ℂ (fun _ : V => Real.pi * I) p from analyticAt_const))).congr
    exact (h.near hz).mono fun _ h' => (upper_eq hab h').symm
  apply (raw_hol hab hz h hp.ne').congr
  filter_upwards [(continuous_im.continuousAt.comp hz.continuousAt).eventually
    (lt_mem_nhds hp)] with x hx
  exact (ite_eq_left hx).symm

theorem lower_hol (hab : a ≤ b) (hz : AnalyticAt ℂ z p) (h : Across e z f a b p)
    (hneg : (z p).im ≤ 0)
    (hc : (z p).im = 0 → AnalyticAt ℂ f p ∧ (z p).re ∈ Ioo a b) :
    AnalyticAt ℂ (lower e z f a b) p := by
  rcases hneg.eq_or_lt with h0|hp
  · obtain ⟨hf,ha,hb⟩ := hc h0
    apply ((trace_hol hab hz h hf ha hb).sub (hf.mul
      (show AnalyticAt ℂ (fun _ : V => Real.pi * I) p from analyticAt_const))).congr
    exact (h.near hz).mono fun _ h' => (lower_eq hab h').symm
  apply (raw_hol hab hz h hp.ne).congr
  filter_upwards [(continuous_im.continuousAt.comp hz.continuousAt).eventually
    (gt_mem_nhds hp)] with x hx
  exact (ite_eq_left hx).symm

def above (K : Set V) (z : V → ℂ) := {p ∈ K | 0 ≤ (z p).im}
def below (K : Set V) (z : V → ℂ) := {p ∈ K | (z p).im ≤ 0}
def cut (K : Set V) (z : V → ℂ) := {p ∈ K | (z p).im = 0}

omit [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V] in
theorem cut_eq (K : Set V) (z : V → ℂ) : above K z ∩ below K z = cut K z := by
  ext p
  exact ⟨fun h => ⟨h.1.1,le_antisymm h.2.2 h.1.2⟩,fun h => ⟨⟨h.1,h.2.ge⟩,⟨h.1,h.2.le⟩⟩⟩

theorem split_of_across (hab : a ≤ b) (hz : ∀ p, AnalyticAt ℂ z p)
    (h : ∀ p ∈ K, Across e z f a b p)
    (hf : AnalyticOnNhd ℂ f (cut K z))
    (hsub : ∀ p ∈ cut K z, (z p).re ∈ Ioo a b) :
    ∃ g k : V → ℂ, AnalyticOnNhd ℂ g (above K z) ∧ AnalyticOnNhd ℂ k (below K z) ∧
      ∀ p ∈ cut K z, ∀ᶠ x in 𝓝 p, f x = g x - k x := by
  let c : ℂ := 2 * Real.pi * I
  have hc : c ≠ 0 := by simp [c,Real.pi_ne_zero,I_ne_zero]
  have hm (p) (hp : p ∈ K) (h0 : (z p).im = 0) :=
    And.intro (hf p ⟨hp,h0⟩) (hsub p ⟨hp,h0⟩)
  refine ⟨fun x => upper e z f a b x / c,fun x => lower e z f a b x / c,
    fun p hp => (upper_hol hab (hz p) (h p hp.1) hp.2 (hm p hp.1)).div analyticAt_const hc,
    fun p hp => (lower_hol hab (hz p) (h p hp.1) hp.2 (hm p hp.1)).div analyticAt_const hc,?_⟩
  intro p hp
  filter_upwards [(h p hp.1).near (hz p)] with x hx
  rw [upper_eq hab hx,lower_eq hab hx,← sub_div,eq_div_iff hc]
  unfold c
  ring

end Oka.Cartan
