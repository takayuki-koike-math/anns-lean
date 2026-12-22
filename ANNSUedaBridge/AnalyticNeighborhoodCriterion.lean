module

public import ANNSUedaBridge.AnalyticNeighborhoodBiholomorphic

/-! # ANNS IV.1.7, 9–11. An isomorphism criterion for each fixed arrow -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1550000
set_option synthInstance.maxHeartbeats 260000
set_option Elab.async false

open scoped Classical
open CategoryTheory Opposite AlgebraicGeometry
open ANNS.ChapterII Ringed ANNS.ChapterIII ComplexGeometry AnalyticGeometry
open QuotientCoherence Coherence LocRingSpC
open Cartier.Pullback Resolution
open JetTopology.FormalPrinciple.Change

attribute [local instance] OpenLift.incl_open

namespace ANM

variable {R S T L : LocRingSpC} {A B C D : ANM}
    {U V W : Opens R.space}

/-- Lemma IV.1.7 for a fixed morphism. The isomorphism on open
neighborhoods must represent this arrow and must match the two ideals. -/
theorem lemma_1_7 (f : A ⟶ B) :
    IsIso f ↔
      ∃ (U : Opens A.X.space) (V : Opens B.X.space) (c : A.support ⊆ U),
        B.support ⊆ V ∧ ∃ (e : A.X.restrict U ≅ B.X.restrict V) (h : Matches A B e),
          (h.rep c).arrow = f := by
  constructor
  · intro hf
    obtain ⟨r,er⟩ := representative f
    obtain ⟨s,es⟩ := representative (inv f)
    obtain ⟨U,c,h⟩ := r.exists_leftOn s (by rw [er,es,IsIso.hom_inv_id])
    obtain ⟨V,d,k⟩ := s.exists_leftOn r (by rw [es,er,IsIso.inv_hom_id])
    have a : A.support ⊆ U ⊓ r.before V := fun _ hx => ⟨c hx,r.before_covers d hx⟩
    have b : B.support ⊆ V ⊓ s.before U := fun _ hx => ⟨d hx,s.before_covers c hx⟩
    exact ⟨_,_,a,b,h.iso k,h.matches k,(h.rep_eq k a).trans er⟩
  · rintro ⟨U,V,c,d,e,h,rfl⟩
    exact h.isIso c d

theorem iso_iff :
    Nonempty (A ≅ B) ↔ ∃ (U : Opens A.X.space) (V : Opens B.X.space),
      A.support ⊆ U ∧ B.support ⊆ V ∧
      ∃ e : A.X.restrict U ≅ B.X.restrict V, Matches A B e := by
  constructor
  · rintro ⟨e⟩
    obtain ⟨U,V,c,d,t,h,_⟩ := (lemma_1_7 e.hom).mp e.isIso_hom
    exact ⟨U,V,c,d,t,h⟩
  · rintro ⟨U,V,c,d,e,h⟩
    exact ⟨h.modelIso c d⟩

end ANM
end
end ANNS.ChapterIV