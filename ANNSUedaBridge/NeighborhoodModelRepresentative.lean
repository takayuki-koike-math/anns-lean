module

public import ANNSUedaBridge.NeighborhoodModelIdeals

/-! # ANNS IV.1.1–6. Representatives on neighborhoods and the image of the center -/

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

/-- Definition IV.1.3. The ideal restricted to the domain is the extension
along the inclusion, as seen at all its stalks. -/
structure Rep (A B : ANM) where
  dom : Opens A.X.space
  covers : A.support ⊆ dom
  map : A.X.restrict dom ⟶ B.X
  respects : Respects A.I B.I (A.X.inclusion dom) map

namespace Rep

variable (f : Rep A B)

/-- Evaluate the representative on a map whose image is in its domain. -/
def acts (a : T ⟶ A.X) (h : Inside a f.dom) : T ⟶ B.X := into a h ≫ f.map

theorem acts_pre (a : T ⟶ A.X) (h : Inside a f.dom) (b : R ⟶ T) :
    f.acts (b ≫ a) (h.comp b) = b ≫ f.acts a h := by
  rw [acts,into_pre,Category.assoc]
  rfl

theorem acts_congr {a b : T ⟶ A.X} (h : Inside a f.dom) (k : Inside b f.dom)
    (e : a = b) : f.acts a h = f.acts b k := by
  subst b
  rfl

theorem respects_acts (a : T ⟶ A.X) (h : Inside a f.dom) :
    Respects A.I B.I a (f.acts a h) := by
  have t := f.respects.pre (into a h)
  rw [into_comp] at t
  exact t

theorem acts_base (a : T ⟶ A.X) (h : Inside a f.dom) (p : T.space) :
    (f.acts a h).val.base p = f.map.val.base ⟨a.val.base p,h p⟩ :=
  congrArg f.map.val.base (Subtype.ext (into_base a h p))

theorem acts_inclusion :
    f.acts (A.X.inclusion f.dom) (inside_inclusion le_rfl) = f.map := by
  have e := into_unique (A.X.inclusion f.dom) (inside_inclusion le_rfl)
    (v:=𝟙 _) (Category.id_comp _)
  rw [acts,e,Category.id_comp]

/-- Lemma IV.1.4, on the underlying sets. -/
theorem lemma_1_4_point (x : A.X.space) (hx : x ∈ A.support) :
    f.map.val.base ⟨x,f.covers hx⟩ ∈ B.support :=
  f.respects.support ⟨x,f.covers hx⟩ hx

theorem maps_center (a : T ⟶ A.X) (h : Inside a f.dom) (p : T.space)
    (hp : a.val.base p ∈ A.support) : (f.acts a h).val.base p ∈ B.support :=
  (f.respects_acts a h).support p hp

end Rep

end ANM
end
end ANNS.ChapterIV