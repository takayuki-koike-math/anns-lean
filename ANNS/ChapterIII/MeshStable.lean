module

public import ANNS.ChapterIII.MeshLocal

/-! # Eventual stability of all simplices near each point of the open union -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000

open Set Function Topology ANNS.SimplicialStars
open scoped Classical
namespace ANNS.ChapterIII.Triangulations

variable {ι : Type} {X : Type} [TopologicalSpace X] {K : PreAbstractSimplicialComplex ι}

namespace Adaptive

open Nested CWBridge Descent

variable {T U : Triangulation X X} {x y : X} {s t r : Finset X} {G : Set (Set X)}
    {σ τ : Finset (Finset X)} {w z : Finset X → ℝ}

variable [Nonempty X] {L : ℕ → Triangulation X X} {m n : ℕ}


open Filter

theorem Stages.stabilizes (h : Stages L G) (hx : ∃ O ∈ G, O ∈ 𝓝 x) :
    ∃ n, ∀ t ∈ (L n).complex.faces, x ∈ patch (L n) t → Fixed (L n) G t := by
  obtain ⟨O,hO,ho⟩ := hx
  obtain ⟨V,hv,k,hk⟩ := bound_near (L 0) x
  obtain ⟨n,hn⟩ := uniform (L 0) (inter_mem hv ho) k
  have hp : 0 ≤ rate k ^ n := pow_nonneg (rate_pos _) _
  refine ⟨n,?_⟩
  intro t ht hm
  refine ⟨ht,?_⟩
  by_contra hu
  obtain ⟨i,hi,hi'⟩ := not_forall.mp hu |>.imp fun _ h => not_forall.mp h
  have hu : ¬ Guard (Safe (L n) G) t := fun e => hi' (e _ hi)
  have hy := (h n).1.closed ht hi
  have h₁ := h.close hk ht hu (mem_of_mem_nhds hv) hm hy
  have hiv : i ∈ V := (hn i fun j => (h₁ j).trans (le_add_of_nonneg_right hp)).1
  apply hi'
  intro s hs hs'
  refine ⟨O,hO,?_⟩
  intro y hys
  have hs₀ : ¬ Guard (Safe (L n) G) s := fun e => hi' (e _ hs')
  have h₂ := h.close hk hs hs₀ hiv ((h n).1.closed hs hs') hys
  exact (hn y fun j => (dist_triangle _ _ _).trans (add_le_add (h₂ j) (h₁ j))).2

omit [Nonempty X] in
theorem near_faces (T : Triangulation X X) (x : X) :
    ∃ V ∈ 𝓝 x, ∀ s, ∀ y ∈ V, y ∈ patch T s → x ∈ patch T s := by
  obtain ⟨t,_,hx⟩ := exists_face (T.homeomorph x).property
  let A (i : X) := {y | 0 < (T.homeomorph y).val i}
  have ho (i : X) : IsOpen (A i) := isOpen_lt continuous_const
    ((continuous_apply i).comp (continuous_subtypeVal.comp T.homeomorph.continuous))
  have hv : ⋂ i ∈ t, A i ∈ 𝓝 x :=
    (isOpen_biInter_finset (fun i _ => ho i)).mem_nhds (mem_iInter₂.mpr hx.2)
  refine ⟨_,hv,?_⟩
  intro s y hy hy'
  exact closedFace_mono (fun i hi => by_contra fun hn =>
    (show 0 < (T.homeomorph y).val i from mem_iInter₂.mp hy i hi).ne' (hy'.2.1 i hn)) hx.1

theorem Stages.finite_stable (h : Stages L G) (hx : ∃ O ∈ G, O ∈ 𝓝 x) :
    ∃ n, ∃ V ∈ 𝓝 x, ∃ F : Finset ((L n).complex.faces),
      ∀ s ∈ (L n).complex.faces, ∀ y ∈ V, y ∈ patch (L n) s →
        Fixed (L n) G s ∧ ∃ a ∈ F, a.val = s := by
  obtain ⟨n,hn⟩ := h.stabilizes hx
  obtain ⟨V,hv,he⟩ := near_faces (L n) x
  have hf := ((L n).locallyFinite.preimage_continuous (L n).homeomorph.continuous).point_finite x
  refine ⟨n,V,hv,hf.toFinset,?_⟩
  intro s hs y hy hm
  have h' := he s y hy hm
  exact ⟨hn s hs h',⟨s,hs⟩,hf.mem_toFinset.mpr h',rfl⟩

end Adaptive
end ANNS.ChapterIII.Triangulations
