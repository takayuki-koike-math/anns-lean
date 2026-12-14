module

public import ANNS.ChapterI.TorusSaddleBar

/-! # I.8.11. The second saddle glues to distinct boundary circles -/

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

variable {c k : ℝ} (hc : 1 < c) (hk : k < 1) (hck : c < 3*k) (hk' : 0 < k)

theorem entry_end (t : Edge) : (entry k hk hk' t).val.2 = k ↔ ends t := by
  change -(piece (-k) _ _ t).val.2 = k ↔ _
  rw [neg_eq_iff_eq_neg,piece_end]

/-- A rectangle glued along its two opposite ends to different boundary
components of a cylinder. The target is the actual closed sublevel. -/
theorem secondHandle :
    Gluing (closedLevel c) (coords ∘ cylinder hc hk hck) (coords ∘ saddle₂ hc hk hck hk')
      (fun p ↦ ends p.1) (fun p ↦ ends p.1) where
  baseEmbedding := coords_embedding.comp (cylinder_embedding hc hk hck)
  handleEmbedding := coords_embedding.comp (saddle₂_embedding hc hk hck hk')
  cover := union_image _ _ _ fun p ↦ by
    rw [cylinder_range,saddle₂_range]
    exact ⟨fun h ↦ h.elim And.right And.right,fun h ↦ (le_total p.1.val.2 k).imp
      (fun e ↦ ⟨e,h⟩) (fun e ↦ ⟨e,h⟩)⟩
  boundary_mem p := by
    rw [comp_apply,coords_mem,saddle₂_range]
    exact fun h ↦ cylinder_face hc hk hck p h.1
  attaching p := by
    rw [comp_apply,coords_mem,cylinder_range]
    have hb := (saddle₂_range hc hk hck hk' _).mp (mem_range_self p)
    rw [← entry_end hk hk']
    exact ⟨fun h ↦ le_antisymm h.1 hb.1,fun h ↦ ⟨h.le,hb.2⟩⟩

theorem second_free_sides (p : Box) :
    (coords (saddle₂ hc hk hck hk' p)).1 = c ↔ ends p.2 := by
  rw [coords_height]
  have hp := hk'.trans_le (entry_bound hk hk' p.1)
  change peak (saddle₂ hc hk hck hk' p).2 * (entry k hk hk' p.1).val.2 = c ↔ _
  rw [← eq_div_iff (ne_of_gt hp)]
  unfold peak
  rw [add_comm,← eq_sub_iff_add_eq]
  exact piece_end (span_lo hc hk hk' p.1) (span_hi hk hck hk' p.1) p.2

theorem second_ends_opposite (p : Box) (hp : ends p.1) :
    ((secondHandle hc hk hck hk').attachMap ⟨p,hp⟩).val.1.val = -p.1.val := by
  let u := ((secondHandle hc hk hck hk').attachMap ⟨p,hp⟩).val
  have hg := coords_embedding.injective ((secondHandle hc hk hck hk').attachMap_spec ⟨p,hp⟩)
  have hg' : piece (cut c k u.2) (cut_lo hc hck _) (cut_hi hk _ _) u.1 = entry k hk hk' p.1 :=
    congrArg Prod.fst hg
  have hu : ends u.1 := ((secondHandle hc hk hck hk').attachMap ⟨p,hp⟩).property
  have hs := congrArg (fun z : circle ↦ z.val.1) hg'
  change 2*(u.1.val * width (cut c k u.2))*√(1-(u.1.val * width (cut c k u.2))^2) =
    -(2*(p.1.val * width (-k))*√(1-(p.1.val * width (-k))^2)) at hs
  have h1 := width_pos (cut_lo hc hck u.2)
  have h2 := width_pos (by linarith : -1 < -k)
  have h3 := sqrt_pos_of_pos (sub_pos.mpr (seg_bound (cut_lo hc hck u.2) (cut_hi hk _ _) u.1))
  have h4 := sqrt_pos_of_pos (sub_pos.mpr (seg_bound (a := -k) (by linarith)
    (by linarith) p.1))
  change u.1.val = -p.1.val
  rcases hu with hu|hu <;> rcases hp with hp|hp <;> rw [hu,hp] <;> norm_num
  all_goals
    rw [hu,hp] at hs
    rw [hu] at h3
    rw [hp] at h4
    simp only [one_mul,mul_neg,neg_mul,neg_neg] at hs h3 h4
    linarith [mul_pos (show 0 < 2 * width (cut c k u.2) by positivity) h3,
      mul_pos (show 0 < 2 * width (-k) by positivity) h4]

end ANNS.TorusHeight.Attach
