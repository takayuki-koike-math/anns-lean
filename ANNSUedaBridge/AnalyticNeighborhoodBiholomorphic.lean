module

public import ANNSUedaBridge.AnalyticNeighborhoodMatch

/-! # ANNS IV.1.7, 9–11. Biholomorphic representatives give invertible arrows -/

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

variable {U : Opens A.X.space} {V : Opens B.X.space}
    {e : A.X.restrict U ≅ B.X.restrict V}

theorem Matches.rep_inv (h : Matches A B e) (c : A.support ⊆ U) (d : B.support ⊆ V) :
    (h.rep c).arrow ≫ (h.symm.rep d).arrow = 𝟙 A := by
  rw [← Rep.arrow_comp,← Rep.arrow_identity]
  apply Rep.arrow_eq.mpr
  apply Rep.Agree.of_forall
  intro T a k l
  rw [Rep.acts_comp,Rep.acts_identity,h.symm.rep_acts]
  have s : Inside a U := k.smaller ((h.rep c).before_le _)
  have r := into_unique ((h.rep c).acts a s) ((h.rep c).acts_inside (V:=V) k)
    (h.rep_acts c a s).symm
  rw [r]
  change ((into a s ≫ e.hom) ≫ e.inv) ≫ A.X.inclusion U = a
  rw [Category.assoc (into a s) e.hom e.inv,Iso.hom_inv_id,Category.comp_id,into_comp]

def Matches.modelIso (h : Matches A B e) (c : A.support ⊆ U) (d : B.support ⊆ V) :
    A ≅ B where
  hom := (h.rep c).arrow
  inv := (h.symm.rep d).arrow
  hom_inv_id := h.rep_inv c d
  inv_hom_id := h.symm.rep_inv d c

theorem Matches.isIso (h : Matches A B e) (c : A.support ⊆ U) (d : B.support ⊆ V) :
    IsIso (h.rep c).arrow :=
  (h.modelIso c d).isIso_hom

theorem Rep.LeftOn.rep_eq {f : Rep A B} {g : Rep B A} (h : f.LeftOn g U)
    (k : g.LeftOn f V) (c : A.support ⊆ U ⊓ f.before V) :
    ((h.matches k).rep c).arrow = f.arrow := by
  apply Rep.arrow_eq.mpr
  apply Rep.Agree.of_forall
  intro T a s t
  change into a s ≫ (h.shrunk V ≫ B.X.inclusion (V ⊓ g.before U)) = _
  rw [h.shrunk_comp]
  exact f.acts_pre_into (U:=U ⊓ f.before V) (inf_le_left.trans h.le) a s

end ANM
end
end ANNS.ChapterIV