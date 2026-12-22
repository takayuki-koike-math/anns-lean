module

public import ANNSUedaBridge.NeighborhoodModelProposition

/-! # ANNS IV.1.7, 9–11. Mutually inverse germs on a common shrinking -/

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
variable (f : Rep A B) (g : Rep B A)

/-- A representative of a left inverse on an entire neighborhood. -/
structure LeftOn (U : Opens A.X.space) : Prop where
  domain : U ≤ f.before g.dom
  left : ∀ {T : LocRingSpC} (a : T ⟶ A.X) (h : Inside a U),
    (f.comp g).acts a (h.smaller domain) = a

theorem exists_leftOn (h : f.arrow ≫ g.arrow = 𝟙 A) :
    ∃ U : Opens A.X.space, A.support ⊆ U ∧ f.LeftOn g U := by
  have e : (f.comp g).Agree (identity A) := arrow_eq.mp h
  obtain ⟨U,c,w⟩ := agree_iff.mp e
  refine ⟨U ⊓ f.before g.dom,fun _ hx => ⟨c hx,f.before_covers g.covers hx⟩,
    inf_le_right,?_⟩
  intro T a k
  have t : Inside a (identity A).dom := fun _ => trivial
  exact (w a (k.smaller inf_le_left) (k.smaller inf_le_right) t).trans (acts_identity _ t)

variable {f g} {U : Opens A.X.space} {V : Opens B.X.space}

theorem LeftOn.le (h : f.LeftOn g U) : U ≤ f.dom :=
  h.domain.trans (f.before_le _)

theorem LeftOn.inverse (h : f.LeftOn g U) (a : T ⟶ A.X) (k : Inside a U)
    (k₁ : Inside a f.dom) (k₂ : Inside (f.acts a k₁) g.dom) :
    g.acts (f.acts a k₁) k₂ = a :=
  (f.acts_comp g a (k.smaller h.domain)).symm.trans (h.left a k)

/-- If we keep precisely the part of U mapping into V, its image
lies in the part of V mapping back into U. -/
theorem LeftOn.into_other (h : f.LeftOn g U) (a : T ⟶ A.X)
    (k : Inside a (U ⊓ f.before V)) :
    Inside (f.acts a (k.smaller (inf_le_left.trans h.le))) (V ⊓ g.before U) := by
  have m := k.smaller (show U ⊓ f.before V ≤ U from inf_le_left)
  have n := f.acts_inside (V:=g.dom) (m.smaller h.domain)
  refine Inside.inf (f.acts_inside (V:=V) (k.smaller inf_le_right)) ?_
  rw [← g.acts_inside_iff n, h.inverse a m _ n]
  exact m

end Rep

end ANM
end
end ANNS.ChapterIV