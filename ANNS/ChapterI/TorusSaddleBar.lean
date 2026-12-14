module

public import ANNS.ChapterI.TorusCutCylinder

/-! # I.8.11. The second handle in each punctured sublevel -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
open Set Function TopologicalSpace

namespace ANNS.TorusHeight.Attach

open Real CircleHeight Topology
open scoped ContDiff

def entry (k : ℝ) (hk : k < 1) (hk' : 0 < k) :=
  rev ∘ piece (-k) (by linarith) (by linarith)

variable {c k : ℝ} (hc : 1 < c) (hk : k < 1) (hck : c < 3*k) (hk' : 0 < k)

theorem entry_bound (t : Edge) : k ≤ (entry k hk hk' t).val.2 := by
  have h := piece_le (a := -k) (by linarith) (by linarith) t
  change k ≤ -(piece (-k) _ _ t).val.2
  linarith

theorem entry_embedding : IsEmbedding (entry k hk hk') :=
  ((continuous_rev.comp (continuous_piece _ _)).isClosedEmbedding
    (rev_injective.comp (piece_injective _ _))).isEmbedding

def spanHeight (c : ℝ) (x : circle) := c/x.val.2 - 2

include hc in
theorem span_lo (t : Edge) : -1 < spanHeight c (entry k hk hk' t) := by
  have h := entry_bound hk hk' t
  have hp := hk'.trans_le h
  have hh := (bounds (entry k hk hk' t).property).2
  unfold spanHeight
  rw [lt_sub_iff_add_lt,lt_div_iff₀ hp]
  linarith

include hck in
theorem span_hi (t : Edge) : spanHeight c (entry k hk hk' t) < 1 := by
  have h := entry_bound hk hk' t
  unfold spanHeight
  rw [sub_lt_iff_lt_add,div_lt_iff₀ (hk'.trans_le h)]
  linarith

def saddle₂ (hc : 1 < c) (hk : k < 1) (hck : c < 3*k) (hk' : 0 < k) (q : Box) : Pairs :=
  (entry k hk hk' q.1,piece (spanHeight c (entry k hk hk' q.1))
    (span_lo hc hk hk' q.1) (span_hi hk hck hk' q.1) q.2)

theorem saddle₂_range (p : Pairs) : p ∈ range (saddle₂ hc hk hck hk') ↔
    k ≤ p.1.val.2 ∧ (coords p).1 ≤ c := by
  have he (x : Pairs) (hx : k ≤ x.1.val.2) :
      (coords x).1 ≤ c ↔ x.2.val.2 ≤ spanHeight c x.1 := by
    rw [coords_height,spanHeight,le_sub_iff_add_le,le_div_iff₀ (hk'.trans_le hx),add_comm]
    rfl
  constructor
  · rintro ⟨q,rfl⟩
    exact ⟨entry_bound hk hk' q.1,(he _ (entry_bound hk hk' q.1)).mpr (piece_le (span_lo hc hk hk' q.1) (span_hi hk hck hk' q.1) q.2)⟩
  · rintro ⟨hp,hx⟩
    have h1 : p.1 ∈ range (entry k hk hk') := by
      rw [entry,rev_piece_range,neg_neg]
      exact hp
    obtain ⟨u,hu⟩ := h1
    have h2 := (he p hp).mp hx
    rw [← hu] at h2
    obtain ⟨v,hv⟩ := (piece_range (span_lo hc hk hk' u) (span_hi hk hck hk' u) p.2).mpr h2
    exact ⟨(u,v),Prod.ext hu hv⟩

theorem saddle₂_embedding : IsEmbedding (saddle₂ hc hk hck hk') := by
  have hh := (entry_embedding hk hk').continuous
  have h : Continuous (saddle₂ hc hk hck hk') := by
    refine Continuous.prodMk (hh.comp continuous_fst) ?_
    apply Continuous.subtype_mk
    apply continuous_arc.comp
    have hw : Continuous width := by unfold width; fun_prop
    have ht : Continuous fun t ↦ spanHeight c (entry k hk hk' t) :=
      (continuous_const.div ((continuous_subtypeVal.comp hh).snd)
        (fun t ↦ (hk'.trans_le (entry_bound hk hk' t)).ne')).sub continuous_const
    exact (continuous_subtypeVal.comp continuous_snd).mul
      (hw.comp (ht.comp continuous_fst))
  refine (h.isClosedEmbedding ?_).isEmbedding
  rintro ⟨s,b⟩ ⟨t,d⟩ he
  have he' : s = t := (entry_embedding hk hk').injective (congrArg Prod.fst he)
  subst t
  exact Prod.ext rfl (piece_injective (span_lo hc hk hk' s) (span_hi hk hck hk' s)
    (congrArg Prod.snd he))

end ANNS.TorusHeight.Attach
