module

public import ANNS.ChapterIII.OrbitFaces

/-! # Weights on barycentric faces of a simplicial orbit space -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000

open Set Function Topology ANNS.SimplicialStars
open scoped Classical
namespace ANNS.ChapterIII.Triangulations

variable {ι : Type} {X : Type} [TopologicalSpace X] {K : PreAbstractSimplicialComplex ι}


namespace Motion

open Nested
variable {κ : Type} {s t : Finset ι} {x y : ι → ℝ}
    {σ τ : Finset (Finset ι)} {w z : Finset ι → ℝ}


variable {G : Subgroup (Equiv.Perm ι)} {e d : Equiv.Perm ι}


open Descent

theorem push_move (he : e ∈ G) :
    push (tag G) (lift (lift e) σ) (move (lift e) w) = push (tag G) σ w := by
  funext v
  unfold push
  rw [Equiv.finsetCongr_apply,Finset.sum_map]
  apply Finset.sum_congr rfl
  intro a _
  change (if tag G (lift e a) = v then move (lift e) w (lift e a) else 0) = _
  rw [tag_lift he,move_at]

theorem push_same (hf : Chain σ) (hw : w ∈ closedFace σ) (hz : z ∈ closedFace σ)
    (he : push (tag G) σ w = push (tag G) σ z) : w = z := by
  funext a
  by_cases ha : a ∈ σ
  · exact (push_value (tag_inj G hf) ha).symm.trans
      ((congrFun he _).trans (push_value (tag_inj G hf) ha))
  exact (hw.2.1 _ ha).trans (hz.2.1 _ ha).symm

theorem push_fibers (h : Chain σ) (k : Chain τ) (hw : Carried w σ)
    (hz : Carried z τ) (hd : ∀ t ∈ τ, Separate G t) :
    push (tag G) σ w = push (tag G) τ z ↔
      ∃ e ∈ G, move e (mean σ w) = mean τ z := by
  constructor
  · intro he
    obtain ⟨s,hs,hl⟩ := h.top hw.nonempty
    obtain ⟨t,ht,hl'⟩ := k.top hz.nonempty
    have hw' := push_carried (tag_inj G h) hw
    rw [he] at hw'
    have him := hw'.unique (push_carried (tag_inj G k) hz)
    obtain ⟨e,he',_,heq⟩ := align h k hs ht hl hl' (hd _ ht) him
    have hm := move_closed (lift e) hw.1
    change move (lift e) w ∈ closedFace (lift (lift e) σ) at hm
    rw [heq] at hm
    refine ⟨e,he',?_⟩
    rw [← mean_move,heq]
    have hp := (push_move (σ := σ) (w := w) he').trans he
    rw [heq] at hp
    rw [push_same k hm hz.1 hp]
  rintro ⟨e,he,hm⟩
  have hm' := move_carried (lift e) hw
  have hh := Nested.unique (lift_chain e h) k hm'.1 hz.1 ((mean_move e σ w).trans hm)
  rw [hh] at hm'
  have ht : lift (lift e) σ = τ := hm'.unique hz
  exact (push_move (σ := σ) (w := w) he).symm.trans (by rw [ht,hh])

end Motion
end ANNS.ChapterIII.Triangulations
