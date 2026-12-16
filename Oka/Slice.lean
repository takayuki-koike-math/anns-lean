module

public import Oka.Split

/-! Splitting on a slice of a compact convex product. Endpoints are taken strictly outside the cut. -/

@[expose] public section
noncomputable section
open Set Filter
open scoped Topology ContDiff Classical
namespace Oka.Cartan
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
open Metric Complex
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]


theorem wider {s : Set ℝ} {a b : ℝ} (hab : a ≤ b) (h : ∀ t ∈ Icc a b, s ∈ 𝓝 t) :
    ∃ l r, l < a ∧ b < r ∧ Icc l r ⊆ s := by
  obtain ⟨u,v,⟨hu,hv⟩,hs⟩ := mem_nhds_iff_exists_Ioo_subset.mp (h a (left_mem_Icc.mpr hab))
  obtain ⟨x,y,⟨hx,hy⟩,ht⟩ := mem_nhds_iff_exists_Ioo_subset.mp (h b (right_mem_Icc.mpr hab))
  obtain ⟨l,hl,hl'⟩ := exists_between hu
  obtain ⟨r,hr,hr'⟩ := exists_between hy
  refine ⟨l,r,hl',hr,?_⟩
  rintro t ⟨htl,htr⟩
  rcases lt_or_ge t a with hta|hta
  · exact hs ⟨hl.trans_le htl,hta.trans hv⟩
  rcases lt_or_ge b t with htb|htb
  · exact ht ⟨hx.trans htb,htr.trans_lt hr'⟩
  exact mem_of_mem_nhds (h t ⟨hta,htb⟩)

variable [FiniteDimensional ℂ V]
variable {K : Set V} {z : V → ℂ} {e : V}

theorem split_slice (hK : IsCompact K) (hz : ∀ p, AnalyticAt ℂ z p)
    (hC : Convex ℝ (cut K z)) (hm : ∀ p ∈ K, ∀ q ∈ cut K z,
      shifted e z p (z q) ∈ cut K z) : Splits (above K z) (below K z) := by
  intro f hf
  rw [cut_eq] at hf ⊢
  by_cases hne : (cut K z).Nonempty
  swap
  · exact ⟨fun _ => 0,fun _ => 0,analyticOnNhd_const,analyticOnNhd_const,
      fun p hp => (hne ⟨p,hp⟩).elim⟩
  have hz' : Continuous z := continuous_iff_continuousAt.mpr (fun x => (hz x).continuousAt)
  have hs : IsCompact (cut K z) := hK.inter_right
    (isClosed_eq (continuous_im.comp hz') continuous_const)
  let w := fun p => (z p).re
  have hw : ContinuousOn w (cut K z) := (continuous_re.comp hz').continuousOn
  obtain ⟨u,hu,humin⟩ := hs.exists_isMinOn hne hw
  obtain ⟨v,hv,hvmax⟩ := hs.exists_isMaxOn hne hw
  let s := {t : ℝ | ∀ p ∈ K, AnalyticAt ℂ f (shifted e z p t)}
  have hu' : ∀ t ∈ Icc (w u) (w v), s ∈ 𝓝 t := by
    intro t ht
    obtain ⟨q,hq,rfl⟩ := hC.isPreconnected.intermediate_value hu hv hw ht
    have he : (w q : ℂ) = z q := Complex.ext rfl hq.2.symm
    apply tube (P := fun t : ℝ => fun p => AnalyticAt ℂ f (shifted e z p t)) hK
    intro p hp
    have hc : Continuous (fun y : ℝ × V => shifted e z y.2 y.1) :=
      continuous_snd.add (((continuous_ofReal.comp continuous_fst).sub
        (hz'.comp continuous_snd)).smul continuous_const)
    have ha := hf _ (hm p hp q hq)
    rw [← he] at ha
    exact hc.continuousAt.tendsto.eventually ha.eventually_analyticAt
  obtain ⟨l,r,hl,hr,hsub⟩ := wider (humin hv) hu'
  exact split_of_across ((hl.trans_le (humin hv)).trans hr).le hz
    (e := e) (fun p hp t ht => hsub ht p hp) hf
    (fun p hp => ⟨hl.trans_le (humin hp),(hvmax hp).trans_lt hr⟩)

end Oka.Cartan
