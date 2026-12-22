module

public import ANNSUedaBridge.NeighborhoodModelAgreement

/-! # ANNS IV.1.1–6. The composition law descends to germs -/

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

namespace Rep

theorem Agree.comp {f f' : Rep A B} {g g' : Rep B C}
    (h : f.Agree f') (k : g.Agree g') : (f.comp g).Agree (f'.comp g') := by
  obtain ⟨U,c,e⟩ := agree_iff.mp h
  obtain ⟨V,d,r⟩ := agree_iff.mp k
  refine agree_iff.mpr ⟨U ⊓ f.before V, fun _ hx => ⟨c hx,f.before_covers d hx⟩,?_⟩
  intro T a ha hf hg
  have e₁ := e a (ha.smaller inf_le_left) (hf.smaller (f.before_le g.dom))
    (hg.smaller (f'.before_le g'.dom))
  have h₁ := f.acts_inside (V:=g.dom) hf
  have h₂ := f'.acts_inside (V:=g'.dom) hg
  have h₃ := f.acts_inside (V:=V) (ha.smaller inf_le_right)
  have h₄ : Inside (f.acts a (hf.smaller (f.before_le g.dom))) g'.dom := e₁.symm ▸ h₂
  rw [acts_comp,acts_comp]
  exact (r _ h₃ h₁ h₄).trans (g'.acts_congr h₄ h₂ e₁)

theorem identityOn_agree (U : Opens A.X.space) (h : A.support ⊆ U) :
    (identityOn A U h).Agree (identity A) := by
  apply Agree.of_forall
  intro T a ha ka
  rw [acts_identityOn,acts_identity]

theorem left_id (f : Rep A B) : ((identity A).comp f).Agree f := by
  apply Agree.of_forall
  intro T a ha ka
  rw [acts_comp]
  exact f.acts_congr _ _ (acts_identity _ _)

theorem right_id (f : Rep A B) : (f.comp (identity B)).Agree f := by
  apply Agree.of_forall
  intro T a ha ka
  rw [acts_comp,acts_identity]

theorem assoc (f : Rep A B) (g : Rep B C) (l : Rep C D) :
    ((f.comp g).comp l).Agree (f.comp (g.comp l)) := by
  apply Agree.of_forall
  intro T a ha ka
  rw [acts_comp,acts_comp f (g.comp l),acts_comp g l]
  exact l.acts_congr _ _ (f.acts_comp g a _)

end Rep

end ANM
end
end ANNS.ChapterIV