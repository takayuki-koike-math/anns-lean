module

public import ANNS.ChapterIII.UedaPlaneSigns

/-! # ANNS V.4.6. Uniformity on a compact center for the auxiliary parameter -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2170000
set_option synthInstance.maxHeartbeats 220000

open scoped Classical
namespace ANNS.ChapterIII.UedaLevi

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7600
open Filter Set Wirtinger Levi
open scoped Topology ContDiff ComplexConjugate
variable {m k : ℕ} {p y : ℂ × ℂ} {f g : ℂ × ℂ → ℂ} {χ : ℂ × ℂ → ℝ} {t ε : ℝ}

namespace Plane

theorem density_near (hg : ContDiffAt ℝ 2 g p) (hc : ContDiffAt ℝ 2 χ p)
    (h : D (co g) p T ≠ 0 ∨ 0 < (levi (rc χ) p T T).re) :
    ∀ᶠ q in 𝓝 p ×ˢ 𝓝[>] (0:ℝ), 0 < density g χ q.1 q.2 := by
  let l := 𝓝 p ×ˢ 𝓝[>] (0:ℝ)
  have hx : Tendsto Prod.fst l (𝓝 p) := tendsto_fst
  have hy : Tendsto Prod.snd l (𝓝[>] (0:ℝ)) := tendsto_snd
  have hd : Tendsto (fun q => D (co g) q.1 T) l (𝓝 (D (co g) p T)) :=
    ((smooth_D (smooth_co hg) T).continuousAt.tendsto).comp hx
  have he : Tendsto (fun q => (levi (rc χ) q.1 T T).re) l (𝓝 (levi (rc χ) p T T).re) :=
    (Complex.continuous_re.tendsto _).comp
      ((levi_limit (rc_smooth hc) le_rfl (tendsto_const_nhds (x := T))
        (tendsto_const_nhds (x := T))).comp hx)
  rcases h with hn | hn
  · have ht := (hd.norm.pow 2).add ((hy.mono_right nhdsWithin_le_nhds).mul he)
    rw [zero_mul,add_zero] at ht
    exact ht.eventually (lt_mem_nhds (sq_pos_of_pos (norm_pos_iff.mpr hn)))
  · have hδ : ∀ᶠ q in l, 0 < q.2 := hy.eventually self_mem_nhdsWithin
    filter_upwards [hδ,he.eventually (lt_mem_nhds hn)] with q hq hq'
    exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos hq hq')

/-- A parameter chosen from a common filter can be made independent of
the point of a compact space. No finite enumeration is required. -/
theorem compact_parameter {X I : Type} [TopologicalSpace X] [CompactSpace X]
    {l : Filter I} {P : X → I → Prop}
    (h : ∀ x : X, ∀ᶠ q in 𝓝 x ×ˢ l, P q.1 q.2) :
    ∀ᶠ i in l, ∀ x : X, P x i := by
  suffices ∀ᶠ i in l, ∀ x ∈ (univ : Set X), P x i from
    this.mono fun _ hi x => hi x (mem_univ _)
  refine isCompact_univ.induction_on (p := fun s : Set X => ∀ᶠ i in l, ∀ x ∈ s, P x i)
    (Eventually.of_forall fun _ _ hx => False.elim hx)
    (fun _ _ he hs => hs.mono fun _ hi x hx => hi x (he hx)) ?_ ?_
  · intro s t hs ht
    filter_upwards [hs,ht] with i hi hj x hx
    exact hx.elim (hi x) (hj x)
  · intro x _
    obtain ⟨a,ha,b,hb,e⟩ := eventually_prod_iff.mp (h x)
    exact ⟨{y | a y},nhdsWithin_le_nhds ha,hb.mono fun _ hi _ hx => e hx hi⟩

end Plane

end ANNS.ChapterIII.UedaLevi
