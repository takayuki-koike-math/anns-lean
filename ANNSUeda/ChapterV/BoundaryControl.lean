module

public import ANNSUeda.ChapterV.PuncturedMaximum

/-! # ANNS V.4.2 and 4.6(ii). Recovering an actual boundary maximum after removing the penalty. -/

@[expose] public section
open Set Filter Function
open scoped Topology Manifold ContDiff
namespace ANNS.ChapterV
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 185000
set_option maxRecDepth 4096
variable {X : Type} [TopologicalSpace X] {Z : Set X}
  {u v ψ φ r s : X → ℝ} {a b c : ℝ}


variable {K : Set X}

theorem attains_outer (hk : IsCompact K) (hi : Z ⊆ interior K)
    (hu : UpperSemicontinuousOn u (K \ Z)) (hp : ∀ x ∈ K \ Z,0 ≤ ψ x)
    (h : ∀ ε : ℝ,0 < ε → OuterControl Z K (penalized u ψ ε)) :
    OuterControl Z K u := by
  obtain ⟨p,hp',_,_⟩ := h 1 one_pos
  have hs : K \ interior K ⊆ K \ Z := fun _ hx => ⟨hx.1,fun h => hx.2 (hi h)⟩
  obtain ⟨y,hy,hm⟩ := UpperSemicontinuousOn.exists_isMaxOn ⟨p,hp'⟩
    (hk.diff isOpen_interior) (hu.mono hs)
  exact ⟨y,hy,(hs hy).2,fun _ hx => limit_boundary h hp hx fun _ hz => hm hz⟩

theorem OuterControl.bounded (hi : Z ⊆ interior K) (h : OuterControl Z K u) :
    BoundedAbove Z u := by
  obtain ⟨x,_,_,hm⟩ := h
  exact ⟨u x,(mem_punctured (subset_interior_iff_mem_nhdsSet.mp hi)).mono fun _ hx => hm hx⟩

theorem nonempty_diff [NeBot (punctured Z)] (hi : Z ⊆ interior K) : (K \ Z).Nonempty :=
  (mem_punctured (subset_interior_iff_mem_nhdsSet.mp hi)).exists

theorem outer_penalty [NeBot (punctured Z)] (hz : IsClosed Z)
    (hk : IsCompact K) (hi : Z ⊆ interior K)
    (hu : UpperSemicontinuousOn u (K \ Z)) (hψ : ContinuousOn ψ (K \ Z))
    (hp : ∀ x ∈ K \ Z,0 ≤ ψ x)
    (hd : Diverges Z ψ) (hs : Slower Z u ψ)
    (hn : ∀ ε : ℝ,0 < ε → ∀ y ∈ interior K \ Z,¬ IsLocalMax (penalized u ψ ε) y) :
    OuterControl Z K u :=
  attains_outer hk hi hu hp fun ε he =>
    outer_of_no_max hz hk (nonempty_diff hi) (penalized_upper hu hψ ε)
      (hs.penalized_limit hd he) (hn ε he)

end
end ANNS.ChapterV
