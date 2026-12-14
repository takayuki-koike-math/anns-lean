module

public import ANNS.ChapterI.TorusFirstHandle

/-! # I.8.11. An annular piece in the punctured torus -/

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

variable {c k : ℝ} (hc : 1 < c) (hk : k < 1) (hck : c < 3*k)

def cut (c k : ℝ) (b : circle) := min k (c/peak b)

include hc hck in
theorem cut_lo (b : circle) : -1 < cut c k b := by
  have hp : 0 < peak b := by linarith [(peak_bounds b).1]
  have : 0 < c := by linarith
  exact lt_min (by linarith) (by linarith [div_pos this hp])

include hk in
theorem cut_hi (c : ℝ) (b : circle) : cut c k b < 1 := (min_le_left _ _).trans_lt hk

def cylinder (hc : 1 < c) (hk : k < 1) (hck : c < 3*k) (q : Edge × circle) : Pairs :=
  (piece (cut c k q.2) (cut_lo hc hck _) (cut_hi hk _ _) q.1,q.2)

theorem cylinder_range (p : Pairs) : p ∈ range (cylinder hc hk hck) ↔
    p.1.val.2 ≤ k ∧ (coords p).1 ≤ c := by
  have hp : 0 < peak p.2 := by linarith [(peak_bounds p.2).1]
  rw [coords_height,mul_comm,← le_div_iff₀ hp,← le_min_iff]
  change _ ↔ p.1.val.2 ≤ cut c k p.2
  rw [← piece_range (cut_lo hc hck _) (cut_hi hk _ _)]
  constructor
  · rintro ⟨q,rfl⟩; exact ⟨q.1,rfl⟩
  · rintro ⟨u,hu⟩; exact ⟨(u,p.2),Prod.ext hu rfl⟩

theorem continuous_cut : Continuous (cut c k) := by
  have hm : Continuous peak := by unfold peak; fun_prop
  exact continuous_const.min (continuous_const.div hm fun b ↦
    (show 0 < peak b by linarith [(peak_bounds b).1]).ne')

theorem cylinder_embedding : IsEmbedding (cylinder hc hk hck) := by
  have h : Continuous (cylinder hc hk hck) := by
    refine Continuous.prodMk ?_ continuous_snd
    apply Continuous.subtype_mk
    apply continuous_arc.comp
    have hw : Continuous width := by unfold width; fun_prop
    exact (continuous_subtypeVal.comp continuous_fst).mul
      (hw.comp (continuous_cut.comp continuous_snd))
  refine (h.isClosedEmbedding ?_).isEmbedding
  rintro ⟨s,b⟩ ⟨t,d⟩ he
  have he' : b = d := congrArg Prod.snd he
  subst d
  exact Prod.ext (piece_injective (cut_lo hc hck b) (cut_hi hk _ b) (congrArg Prod.fst he)) rfl

theorem cylinder_face (q : Edge × circle) (he : k ≤ (cylinder hc hk hck q).1.val.2) :
    ends q.1 := by
  apply (piece_end (cut_lo hc hck q.2) (cut_hi hk _ q.2) q.1).mp
  exact le_antisymm (piece_le _ _ _) ((min_le_left _ _).trans he)

end ANNS.TorusHeight.Attach
