module

public import ANNSUeda.ChapterV.Growth

/-! # ANNS V.4.1. Compactness turns local comparison constants into one common constant. -/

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


theorem uniform_constant (hc : IsCompact Z) (P : ℝ → X → Prop)
    (hm : ∀ a b : ℝ, a ≤ b → ∀ x,P a x → P b x)
    (h : ∀ p ∈ Z,∃ a : ℝ,0 < a ∧ ∀ᶠ x in 𝓝[Zᶜ] p,P a x) :
    ∃ a : ℝ,0 < a ∧ ∀ᶠ x in punctured Z,P a x := by
  let Q (s : Set X) := ∃ a : ℝ,0 < a ∧ ∀ p ∈ s,∀ᶠ x in 𝓝 p,x ∉ Z → P a x
  suffices Q Z by
    obtain ⟨a,ha,hz⟩ := this
    exact ⟨a,ha,eventually_punctured_iff.mpr
      fun p hp => eventually_inf_principal.mpr (hz p hp)⟩
  apply hc.induction_on (p := Q)
  · exact ⟨1,one_pos,fun _ h => h.elim⟩
  · rintro U V hs ⟨a,ha,hv⟩
    exact ⟨a,ha,fun p hp => hv p (hs hp)⟩
  · rintro U V ⟨a,ha,hu⟩ ⟨b,hb,hv⟩
    refine ⟨max a b,lt_max_of_lt_left ha,?_⟩
    rintro p (hp|hp)
    · exact (hu p hp).mono fun x hx hn => hm _ _ (le_max_left _ _) x (hx hn)
    exact (hv p hp).mono fun x hx hn => hm _ _ (le_max_right _ _) x (hx hn)
  intro p hp
  obtain ⟨a,ha,hh⟩ := h p hp
  have he : ∀ᶠ x in 𝓝 p,x ∉ Z → P a x := eventually_inf_principal.mp hh
  exact ⟨{q | ∀ᶠ x in 𝓝 q,x ∉ Z → P a x},nhdsWithin_le_nhds (eventually_eventually_nhds.mpr he),
    a,ha,fun _ hq => hq⟩

theorem comparable_iff (hc : IsCompact Z) :
    Comparable Z u v ↔ ∀ p ∈ Z,ComparableAt (𝓝[Zᶜ] p) u v := by
  constructor
  · intro h p hp
    exact h.mono (inf_le_inf_right _ (nhds_le_nhdsSet hp))
  intro h
  apply uniform_constant hc _ _ h
  intro a b hab x hx
  exact ⟨hx.1,hx.2.1,hx.2.2.1.trans (mul_le_mul_of_nonneg_right hab hx.2.1),
    hx.2.2.2.trans (mul_le_mul_of_nonneg_right hab hx.1)⟩

theorem slower_local :
    Slower Z u ψ ↔ ∀ p ∈ Z,∀ ε : ℝ,0 < ε → ∀ᶠ x in 𝓝[Zᶜ] p,|u x| ≤ ε * ψ x := by
  constructor
  · exact fun h p hp ε he => eventually_punctured_iff.mp (h ε he) p hp
  exact fun h ε he => eventually_punctured_iff.mpr fun p hp => h p hp ε he

theorem bounded_local (hc : IsCompact Z) :
    BoundedAbove Z u ↔ ∀ p ∈ Z,∃ M : ℝ,∀ᶠ x in 𝓝[Zᶜ] p,u x ≤ M := by
  constructor
  · rintro ⟨M,hM⟩ p hp
    exact ⟨M,eventually_punctured_iff.mp hM p hp⟩
  intro h
  obtain ⟨M,_,hM⟩ := uniform_constant hc (fun a x => u x ≤ a)
    (fun _ _ hab _ hx => hx.trans hab) (by
      intro p hp
      obtain ⟨N,hn⟩ := h p hp
      exact ⟨max 1 N,lt_max_of_lt_left one_pos,hn.mono fun _ hx => hx.trans (le_max_right _ _)⟩)
  exact ⟨M,hM⟩

end
end ANNS.ChapterV
