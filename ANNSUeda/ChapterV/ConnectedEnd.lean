module

public import ANNSUeda.ChapterV.End

/-! # ANNS V.4.6(ii). Propagation through a connected center with locally connected complement. -/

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


variable {U V W : Set X}

def ConnectedEnd (Z : Set X) : Prop :=
  ∀ U V : Set X,IsOpen U → IsOpen V → Disjoint U V →
    (∀ᶠ x in punctured Z,x ∈ U ∪ V) →
    (∀ᶠ x in punctured Z,x ∈ U) ∨ (∀ᶠ x in punctured Z,x ∈ V)

theorem eventually_side :
    (∀ᶠ x in punctured Z,x ∈ U) ↔ Z ⊆ interior (Z ∪ U) := by
  constructor
  · intro he
    obtain ⟨W,ho,hs,hh⟩ := eventually_punctured.mp he
    apply hs.trans
    apply interior_maximal _ ho
    intro x hx
    by_cases hz : x ∈ Z
    · exact .inl hz
    exact .inr (hh x ⟨hx,hz⟩)
  intro h
  exact eventually_punctured.mpr
    ⟨_,isOpen_interior,h,fun _ hx => (interior_subset hx.1).resolve_left hx.2⟩

theorem connected_end (hc : IsPreconnected Z) (hi : interior Z = ∅)
    (hl : ∀ p ∈ Z,∀ D ∈ 𝓝 p,∃ W : Set X,IsOpen W ∧ p ∈ W ∧ W ⊆ D ∧ IsPreconnected (W \ Z)) :
    ConnectedEnd Z := by
  intro U V hu hv hd he
  rw [eventually_side,eventually_side]
  obtain ⟨D,ho,hs,hD⟩ := eventually_punctured.mp he
  have hdis : Disjoint (interior (Z ∪ U)) (interior (Z ∪ V)) := by
    rw [Set.disjoint_iff_inter_eq_empty]
    apply Set.eq_empty_of_subset_empty
    rw [← hi]
    apply interior_maximal _ (isOpen_interior.inter isOpen_interior)
    intro x hx
    by_contra hn
    exact Set.disjoint_left.mp hd ((interior_subset hx.1).resolve_left hn)
      ((interior_subset hx.2).resolve_left hn)
  have hcov : Z ⊆ interior (Z ∪ U) ∪ interior (Z ∪ V) := by
    intro p hp
    obtain ⟨W,hw,hp',hw',hk⟩ := hl p hp D (ho.mem_nhds (hs hp))
    have hsub : W \ Z ⊆ U ∪ V := fun x hx => hD x ⟨hw' hx.1,hx.2⟩
    have hside {S : Set X} (h : W \ Z ⊆ S) : p ∈ interior (Z ∪ S) := by
      apply interior_maximal _ hw hp'
      intro x hx
      exact or_iff_not_imp_left.mpr fun hn => h ⟨hx,hn⟩
    by_cases hn : ((W \ Z) ∩ U).Nonempty
    · exact .inl (hside (hk.subset_left_of_subset_union hu hv hd hsub hn))
    exact .inr (hside fun x hx => (hsub hx).resolve_left (fun he => hn ⟨x,hx,he⟩))
  by_cases hn : (Z ∩ interior (Z ∪ U)).Nonempty
  · exact .inl (hc.subset_left_of_subset_union isOpen_interior isOpen_interior hdis hcov hn)
  exact .inr fun x hx => (hcov hx).resolve_left fun h => hn ⟨x,hx,h⟩

end
end ANNS.ChapterV
