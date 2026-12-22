module

public import ANNSUedaBridge.AnalyticNeighborhoodShrinking

/-! # ANNS IV.1.7, 9–11. Preservation of the full ideal by a local isomorphism -/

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

/-- The last equality of Lemma IV.1.7, before restriction to the support. -/
def Matches (A B : ANM) {U : Opens A.X.space} {V : Opens B.X.space}
    (e : A.X.restrict U ≅ B.X.restrict V) : Prop :=
  extendIdeal (e.hom ≫ B.X.inclusion V) B.I = extendIdeal (A.X.inclusion U) A.I

variable {U : Opens A.X.space} {V : Opens B.X.space}
    {e : A.X.restrict U ≅ B.X.restrict V}

theorem Matches.respects (h : Matches A B e) :
    Respects A.I B.I (A.X.inclusion U) (e.hom ≫ B.X.inclusion V) := by
  unfold Matches at h
  unfold Respects
  rw [h]
  exact Below.refl _

theorem Matches.symm (h : Matches A B e) : Matches B A e.symm := by
  unfold Matches at h ⊢
  change extendIdeal (e.inv ≫ A.X.inclusion U) A.I = _
  rw [Resolution.extend_comp,← h,← Resolution.extend_comp,← Category.assoc,
    Iso.inv_hom_id,Category.id_comp]

theorem matches_iff :
    Matches A B e ↔
      Respects A.I B.I (A.X.inclusion U) (e.hom ≫ B.X.inclusion V) ∧
      Respects B.I A.I (B.X.inclusion V) (e.inv ≫ A.X.inclusion U) := by
  refine ⟨fun h => ⟨h.respects,h.symm.respects⟩,?_⟩
  rintro ⟨h,k⟩
  have t := k.pre e.hom
  rw [← Category.assoc,Iso.hom_inv_id,Category.id_comp] at t
  apply DefiningIdeal.ext_stalk
  intro p
  exact le_antisymm (h p) (t p)

theorem Rep.LeftOn.matches {f : Rep A B} {g : Rep B A}
    (h : f.LeftOn g U) (k : g.LeftOn f V) : Matches A B (h.iso k) :=
  matches_iff.mpr ⟨h.shrunk_respects V,k.shrunk_respects U⟩

/-- The representative associated to a biholomorphic map preserving the ideal. -/
def Matches.rep (h : Matches A B e) (c : A.support ⊆ U) : Rep A B where
  dom := U
  covers := c
  map := e.hom ≫ B.X.inclusion V
  respects := h.respects

theorem Matches.rep_acts (h : Matches A B e) (c : A.support ⊆ U)
    (a : T ⟶ A.X) (k : Inside a U) :
    (h.rep c).acts a k = (into a k ≫ e.hom) ≫ B.X.inclusion V := by
  rw [Category.assoc]
  rfl

end ANM
end
end ANNS.ChapterIV