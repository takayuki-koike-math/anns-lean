module

public import Oka.Removable

/-! # ANNS III.2.43. A separation of a dense subspace has a common boundary point -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000

set_option synthInstance.maxHeartbeats 240000
namespace ANNS.ChapterIII.Parametrization
open Filter Set
open scoped Topology Classical

variable {V B : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup B] [NormedSpace ℂ B]
    {Z T : Set V} {π : V → B} {a : V} {t : V → ℂ}
    {n m k : ℕ} {c : Fin (k+1) → B → ℂ} {d : B → ℂ} {J : B × ℂ → V}

section Topology
variable {X : Type} [TopologicalSpace X] {U E G H : Set X}

theorem common_boundary (hu : IsPreconnected U) (hs : E ⊆ U) (hd : U ⊆ closure E)
    (he : E ⊆ G ∪ H) (hg : (E ∩ G).Nonempty) (hh : (E ∩ H).Nonempty) :
    ∃ p ∈ U, p ∈ closure (E ∩ G) ∧ p ∈ closure (E ∩ H) := by
  have hc : U ⊆ closure (E ∩ G) ∪ closure (E ∩ H) := by
    rw [← closure_union,← Set.inter_union_distrib_left,Set.inter_eq_self_of_subset_left he]
    exact hd
  obtain ⟨x,hx⟩ := hg
  obtain ⟨y,hy⟩ := hh
  exact isPreconnected_closed_iff.mp hu _ _ isClosed_closure isClosed_closure hc
    ⟨x,hs hx.1,subset_closure hx⟩
    ⟨y,hs hy.1,subset_closure hy⟩

def flag (G : Set X) (x : X) : ℂ := if x ∈ G then 1 else 0

omit [TopologicalSpace X] in
theorem flag_bound (G : Set X) (x : X) : ‖flag G x‖ ≤ 1 := by
  unfold flag
  split <;> simp

theorem flag_closure {p : X} (hne : ¬ (E ∩ (G ∩ H)).Nonempty)
    (hg : p ∈ closure (E ∩ G)) (hh : p ∈ closure (E ∩ H))
    {F : X → ℂ} (hf : ContinuousAt F p) (he : ∀ᶠ x in 𝓝 p, x ∈ E → F x = flag G x) : False := by
  have hl : F p = 1 := by
    by_contra ht
    obtain ⟨x,⟨hx,hg'⟩,he',hn⟩ := ((mem_closure_iff_frequently.mp hg).and_eventually
      (he.and (hf.eventually_ne ht))).exists
    exact hn ((he' hx).trans (ite_eq_left hg'))
  have hr : F p = 0 := by
    by_contra ht
    obtain ⟨x,⟨hx,hh'⟩,he',hn⟩ := ((mem_closure_iff_frequently.mp hh).and_eventually
      (he.and (hf.eventually_ne ht))).exists
    exact hn ((he' hx).trans (ite_eq_right fun hx' ↦ hne ⟨x,hx,hx',hh'⟩))
  exact one_ne_zero (hl.symm.trans hr)

end Topology

end ANNS.ChapterIII.Parametrization
