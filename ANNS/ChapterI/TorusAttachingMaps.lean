module

public import ANNS.ChapterI.TorusSecondHandle

/-! # I.8.11. Smooth attaching coordinates at the two saddle levels -/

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

theorem first_faces (p : Box) (hp : ends p.2) :
    (firstHandle.attachMap ⟨p,hp⟩).val.1 = p.1 ∧
    (firstHandle.attachMap ⟨p,hp⟩).val.2.val = -p.2.val := by
  let q := (firstHandle.attachMap ⟨p,hp⟩).val
  have he : bottom q = saddle₁ p := coords_embedding.injective (firstHandle.attachMap_spec ⟨p,hp⟩)
  refine ⟨half_embedding.injective (congrArg Prod.fst he),?_⟩
  have hv : rev (half q.2) = half p.2 := congrArg Prod.snd he
  have h2 : half q.2 = rev (half p.2) := (rev_rev _).symm.trans (congrArg rev hv)
  have hh : (half p.2).val.2 = 0 :=
    (piece_end (a := 0) (by norm_num) (by norm_num) p.2).mpr hp
  have hc : coord (rev (half p.2)).val = -coord (half p.2).val := by
    change -(half p.2).val.1 / √(2 * (1 - -(half p.2).val.2)) = -(_ / √(2*(1-(half p.2).val.2)))
    rw [hh,neg_zero,neg_div]
  rw [← h2] at hc
  change coord (arc (q.2.val * width 0)) = -coord (arc (p.2.val * width 0)) at hc
  rw [coord_arc (seg_bound (a := 0) (by norm_num) (by norm_num) q.2),
    coord_arc (seg_bound (a := 0) (by norm_num) (by norm_num) p.2),← neg_mul] at hc
  exact mul_right_cancel₀ (width_pos (by norm_num : (-1:ℝ) < 0)).ne' hc

variable {c k : ℝ} (hc : 1 < c) (hk : k < 1) (hck : c < 3*k) (hk' : 0 < k)

theorem second_face_map (p : Box) (hp : ends p.1) :
    ((secondHandle hc hk hck hk').attachMap ⟨p,hp⟩).val.2.val =
      seg (c/k-2) p.2.val := by
  have hg := coords_embedding.injective ((secondHandle hc hk hck hk').attachMap_spec ⟨p,hp⟩)
  have he := congrArg (fun x : Pairs ↦ x.2.val) hg
  refine he.trans ?_
  change seg (c/(entry k hk hk' p.1).val.2-2) p.2.val = _
  rw [(entry_end hk hk' p.1).mpr hp]

def unseg (a : ℝ) (x : ℝ × ℝ) := coord x / width a

theorem face_chart {a : ℝ} (lo : -1 < a) (hi : a < 1) (t : Edge) :
    unseg a (seg a t.val) = t.val ∧ ContDiffAt ℝ ∞ (seg a) t.val ∧
      ContDiffAt ℝ ∞ (unseg a) (seg a t.val) := by
  have hm : (seg a t.val).2 < 1 := (piece_le lo hi t).trans_lt hi
  refine ⟨?_,smooth_piece lo hi t,(smooth_coord hm).div_const _⟩
  rw [unseg,seg,coord_arc (seg_bound lo hi t),mul_div_cancel_right₀ _ (width_pos lo).ne']

include hc hk hck hk' in
theorem second_face_smooth (t : Edge) :
    unseg (c/k-2) (seg (c/k-2) t.val) = t.val ∧
    ContDiffAt ℝ ∞ (seg (c/k-2)) t.val ∧
    ContDiffAt ℝ ∞ (unseg (c/k-2)) (seg (c/k-2) t.val) := by
  apply face_chart
  · rw [lt_sub_iff_add_lt,lt_div_iff₀ hk']; linarith
  · rw [sub_lt_iff_lt_add,div_lt_iff₀ hk']; linarith

theorem second_choice {a : ℝ} (lo : 1 < a) (hi : a < 3) :
    ∃ b : ℝ, 0 < b ∧ b < 1 ∧ a < 3*b := ⟨(a+3)/6,by linarith,by linarith,by linarith⟩

end ANNS.TorusHeight.Attach
