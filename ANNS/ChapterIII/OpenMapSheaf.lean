module

public import ANNS.ChapterIII.OpenMapSections

/-! # ANNS III.2.71–72. The glued homomorphism of structure sheaves -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.StrictBlowup.Descent

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC Filter Set
open scoped Topology Classical
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
variable {R T S L B C : LocRingSpC} {α : Type}
open Modification IdentityGluing Cartier Cartier.Pullback
open QuotientCoherence (germAt germAt_res)
attribute [local instance] OpenLift.incl_open
variable {U : Opens R.space} {V : Opens T.space} {x : T.space}

attribute [local instance] Family.immersion
variable (D : Family T R α)

def Family.pullRing (U : Opens R.space) : Sections R.space U →+* Sections T.space (D.pre U) where
  toFun := D.pull
  map_zero' := by
    apply D.pull_eq
    intro j p hx hy
    simp only [read,map_zero]
  map_one' := by
    apply D.pull_eq
    intro j p hx hy
    simp only [read,map_one]
  map_add' s t := by
    apply D.pull_eq
    intro j p hx hy
    have hs := D.match_pull s j p hx hy
    have ht := D.match_pull t j p hx hy
    simp only [read,map_add] at hs ht ⊢
    rw [hs,ht]
  map_mul' s t := by
    apply D.pull_eq
    intro j p hx hy
    have hs := D.match_pull s j p hx hy
    have ht := D.match_pull t j p hx hy
    simp only [read,map_mul] at hs ht ⊢
    rw [hs,ht]

theorem Family.naturality {W : Opens R.space} (i : W ⟶ U) (s : Sections R.space U) :
    D.pull (U := W) (R.space.presheaf.map i.op s) =
      T.space.presheaf.map ((Opens.map D.base).map i).op (D.pull s) := by
  apply D.pull_eq
  intro j p hx hy
  unfold read
  exact (congrArg (sharp (D.i j) p) (germAt_res (R := T)
    ((Opens.map D.base).map i).le hx (D.pull s))).trans
    ((D.match_pull s j p (((Opens.map D.base).map i).le hx) (i.le hy)).trans
      (congrArg (sharp (D.v j) p) (germAt_res (R := R) i.le hy s)).symm)

def Family.sheafMap : R.space.sheaf ⟶
    (TopCat.Sheaf.pushforward CommRingCat D.base).obj T.space.sheaf where
  hom := {
    app := fun U => CommRingCat.ofHom (D.pullRing U.unop)
    naturality := by
      intro U V i
      ext s
      exact D.naturality i.unop s }

def Family.ringed : T.space.toRingedSpace ⟶ R.space.toRingedSpace :=
  definition_3_92 (X := T.space.toRingedSpace) (Y := R.space.toRingedSpace) D.base D.sheafMap

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.StrictBlowup.Descent
