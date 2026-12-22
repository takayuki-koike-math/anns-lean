module

public import ANNSUedaBridge.NeighborhoodModelDomain

/-! # ANNS IV.1.1–6. Composition of representatives and identities on arbitrary neighborhoods -/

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

/-- Identity with any permitted domain (Definition IV.1.5). -/
def identityOn (A : ANM) (U : Opens A.X.space) (h : A.support ⊆ U) : Rep A A where
  dom := U
  covers := h
  map := A.X.inclusion U
  respects := Below.refl _

theorem acts_identityOn {U : Opens A.X.space} (c : A.support ⊆ U) (a : T ⟶ A.X)
    (h : Inside a (identityOn A U c).dom) : (identityOn A U c).acts a h = a :=
  into_comp a h

def identity (A : ANM) := identityOn A ⊤ (fun _ _ => trivial)

theorem acts_identity (a : T ⟶ A.X) (h : Inside a (identity A).dom) :
    (identity A).acts a h = a := into_comp a h

variable (f : Rep A B) (g : Rep B C)

/-- Restrict to the relative preimage of the next domain and compose.
The image-ideal conditions compose by extension and transitivity. -/
def comp : Rep A C where
  dom := f.before g.dom
  covers := f.before_covers g.covers
  map := g.acts _ (f.acts_inside (V:=g.dom)
    (inside_inclusion (R:=A.X) (U:=f.before g.dom) le_rfl))
  respects := (f.respects_acts _ _).trans (g.respects_acts _ _)

theorem acts_comp (a : T ⟶ A.X) (h : Inside a (f.comp g).dom) :
    (f.comp g).acts a h =
      g.acts (f.acts a (h.smaller (f.before_le g.dom))) (f.acts_inside (V:=g.dom) h) := by
  change into a h ≫ g.acts _ _ = _
  rw [← acts_pre]
  exact g.acts_congr _ _ (f.acts_pre_into (f.before_le g.dom) a h)

end Rep

end ANM
end
end ANNS.ChapterIV