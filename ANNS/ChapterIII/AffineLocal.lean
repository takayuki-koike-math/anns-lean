module

public import ANNS.ChapterIII.AffineSigns

/-! # Local finiteness of the closed sign cells -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

open Set Function Topology Filter ANNS.SimplicialStars
open scoped Classical
namespace ANNS.ChapterIII.Triangulations

variable {E J : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

namespace Walls

variable {A : Walls E J} {x y z : E} {i j : J} {p q : A.Label}


open Metric

theorem unchanged {V : Set E} (hV : IsPreconnected V) (hx : x ∈ V)
    (hy : y ∈ V) (h : ¬ (A.wall i ∩ V).Nonempty) (hp : 0 < A.test i x) :
    0 < A.test i y := by
  by_contra! hn
  obtain ⟨u,hu,he⟩ := hV.intermediate_value hy hx
    (test_continuous A i).continuousOn (show (0 : ℝ) ∈ Icc _ _ from ⟨hn,hp.le⟩)
  exact h ⟨u,he,hu⟩

theorem local_cells (h : LocallyFinite A.wall) : LocallyFinite A.cell := by
  intro x
  obtain ⟨U,hu,hf⟩ := h x
  obtain ⟨r,hr,hr'⟩ := Metric.mem_nhds_iff.mp hu
  let V := ball x r
  let F := {i | (A.wall i ∩ U).Nonempty}
  let C := {q | (A.cell q ∩ V).Nonempty}
  have hg (i : J) (hi : i ∉ F) (q : A.Label) (hq : q ∈ C) :
      i ∈ q.val ↔ 0 < A.test i x := by
    obtain ⟨y,hc,hy⟩ := hq
    have hd : ¬ (A.wall i ∩ V).Nonempty :=
      fun t => hi (t.mono (inter_subset_inter_right _ hr'))
    have hm : x ∈ V := mem_ball_self hr
    constructor
    · intro hq
      have hn : A.test i y ≠ 0 := fun he => hd ⟨y,he,hy⟩
      exact unchanged (convex_ball x r).isPreconnected hy hm hd ((inside hc hq).lt_of_ne hn.symm)
    exact fun hp => hc (unchanged (convex_ball x r).isPreconnected hm hy hd hp)
  have : Finite F := hf.to_subtype
  let f (q : C) : Set F := {i | i.val ∈ q.val.val}
  have hi : Injective f := by
    intro a b he
    apply Subtype.ext
    apply Subtype.ext
    ext i
    by_cases h : i ∈ F
    · exact Set.ext_iff.mp he ⟨i,h⟩
    exact (hg _ h _ a.property).trans (hg _ h _ b.property).symm
  exact ⟨V,ball_mem_nhds _ hr,Finite.of_injective f hi⟩

theorem opens (h : LocallyFinite A.cell) (x : E) : ∀ᶠ y in 𝓝 x, A.code x ≤ A.code y := by
  let W := {q | ¬ A.code x ≤ q}
  have hc : IsClosed (⋃ q : W, A.cell q.val) :=
    (h.comp_injective Subtype.val_injective).isClosed_iUnion (fun q => closed_cell q.val)
  have hn : x ∉ ⋃ q : W, A.cell q.val := by
    intro hm
    obtain ⟨q,hq⟩ := mem_iUnion.mp hm
    exact q.property hq
  filter_upwards [hc.isOpen_compl.mem_nhds hn] with y hy
  exact by_contra fun h => hy (mem_iUnion.mpr ⟨⟨A.code y,h⟩,show A.code y ≤ A.code y from le_rfl⟩)

structure Regular (A : Walls E J) : Prop where
  locally_finite : LocallyFinite A.cell
  compact : ∀ q, IsCompact (A.cell q)

theorem Regular.below (h : A.Regular) (q : A.Label) : (Iic q).Finite := by
  refine (h.locally_finite.finite_nonempty_inter_compact (h.compact q)).subset ?_
  intro p hp
  exact ⟨center p,center_mem _,smaller hp (center_mem p)⟩

theorem Regular.rank (h : A.Regular) (he : p < q) :
    (Iic p).ncard < (Iic q).ncard :=
  ncard_lt_ncard (Iic_ssubset_Iic.mpr he) (h.below q)

end Walls
end ANNS.ChapterIII.Triangulations
