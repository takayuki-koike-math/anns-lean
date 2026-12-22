module

public import ANNSUedaBridge.NeighborhoodModelComposition

/-! # ANNS IV.1.1–6. Equality of holomorphic maps after shrinking around the entire center -/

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

variable {f g l : Rep A B}

/-- Definition IV.1.3, with equality of maps of ringed spaces on a single
common neighborhood, including equality of their pullbacks on sections. -/
def Agree (f g : Rep A B) : Prop :=
  ∃ U : Opens A.X.space, A.support ⊆ U ∧ ∃ h : U ≤ f.dom, ∃ k : U ≤ g.dom,
    inclusionLE h ≫ f.map = inclusionLE k ≫ g.map

theorem agree_iff : f.Agree g ↔ ∃ U : Opens A.X.space, A.support ⊆ U ∧
    ∀ {T : LocRingSpC} (a : T ⟶ A.X), Inside a U →
      ∀ (h : Inside a f.dom) (k : Inside a g.dom), f.acts a h = g.acts a k := by
  constructor
  · rintro ⟨U,c,h,k,e⟩
    refine ⟨U,c,?_⟩
    intro T a ha hf hg
    have t := congrArg (fun m => into a ha ≫ m) e
    rw [← Category.assoc,← Category.assoc,into_inclusion,into_inclusion] at t
    exact t
  · rintro ⟨U,c,e⟩
    let W := U ⊓ (f.dom ⊓ g.dom)
    have hc : A.support ⊆ W := fun x hx => ⟨c hx,f.covers hx,g.covers hx⟩
    have hf : W ≤ f.dom := inf_le_right.trans inf_le_left
    have hg : W ≤ g.dom := inf_le_right.trans inf_le_right
    exact ⟨W,hc,hf,hg,e (A.X.inclusion W) (inside_inclusion inf_le_left)
      (inside_inclusion hf) (inside_inclusion hg)⟩

theorem Agree.of_forall (e : ∀ {T : LocRingSpC} (a : T ⟶ A.X)
    (h : Inside a f.dom) (k : Inside a g.dom), f.acts a h = g.acts a k) :
    f.Agree g :=
  agree_iff.mpr ⟨⊤,fun _ _ => trivial, fun a _ => e a⟩

theorem Agree.refl (f : Rep A B) : f.Agree f := Agree.of_forall fun _ _ _ => rfl

theorem Agree.symm (h : f.Agree g) : g.Agree f := by
  obtain ⟨U,c,hf,hg,e⟩ := h
  exact ⟨U,c,hg,hf,e.symm⟩

theorem Agree.trans (h : f.Agree g) (k : g.Agree l) : f.Agree l := by
  obtain ⟨U,c,e⟩ := agree_iff.mp h
  obtain ⟨V,d,r⟩ := agree_iff.mp k
  refine agree_iff.mpr ⟨U ⊓ (V ⊓ g.dom),fun x hx => ⟨c hx,d hx,g.covers hx⟩,?_⟩
  intro T a ha hf hl
  have hg : Inside a g.dom := ha.smaller (inf_le_right.trans inf_le_right)
  exact (e a (ha.smaller inf_le_left) hf hg).trans
    (r a (ha.smaller (inf_le_right.trans inf_le_left)) hg hl)

end Rep

end ANM
end
end ANNS.ChapterIV