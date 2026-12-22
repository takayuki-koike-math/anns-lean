module

public import ANNSUedaBridge.NeighborhoodModelLaws

/-! # ANNS IV.1.1–6. The category of analytic neighborhood models -/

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

instance repSetoid (A B : ANM) : Setoid (Rep A B) where
  r := Rep.Agree
  iseqv := ⟨Rep.Agree.refl, Rep.Agree.symm, Rep.Agree.trans⟩

/-- Morphisms in Definition IV.1.3. -/
abbrev Germ (A B : ANM) := Quotient (repSetoid A B)

def compose (a : Germ A B) (b : Germ B C) : Germ A C :=
  Quotient.liftOn₂ a b (fun f g => ⟦f.comp g⟧)
    (fun _ _ _ _ h k => Quotient.sound (Rep.Agree.comp h k))

/-- Definition IV.1.5 and Proposition IV.1.6. -/
instance proposition_1_6 : Category ANM where
  Hom := Germ
  id A := ⟦Rep.identity A⟧
  comp := compose
  id_comp f := Quotient.inductionOn f (fun a => Quotient.sound a.left_id)
  comp_id f := Quotient.inductionOn f (fun a => Quotient.sound a.right_id)
  assoc f g h := Quotient.inductionOn₃ f g h (fun a b c => Quotient.sound (a.assoc b c))

/-- The arrow represented by a holomorphic map on a neighborhood. -/
def Rep.arrow (f : Rep A B) : A ⟶ B := ⟦f⟧

theorem Rep.arrow_eq {f g : Rep A B} : f.arrow = g.arrow ↔ f.Agree g :=
  by
    change (⟦f⟧ : Germ A B) = ⟦g⟧ ↔ f ≈ g
    exact Quotient.eq

theorem Rep.arrow_comp (f : Rep A B) (g : Rep B C) : (f.comp g).arrow = f.arrow ≫ g.arrow :=
  rfl

theorem Rep.arrow_identity (A : ANM) : (Rep.identity A).arrow = 𝟙 A := rfl

theorem Rep.arrow_identityOn (U : Opens A.X.space) (c : A.support ⊆ U) :
    (Rep.identityOn A U c).arrow = 𝟙 A :=
  Rep.arrow_eq.mpr (Rep.identityOn_agree U c)

theorem representative (f : A ⟶ B) : ∃ g : Rep A B, g.arrow = f := Quotient.exists_rep f

end ANM
end
end ANNS.ChapterIV