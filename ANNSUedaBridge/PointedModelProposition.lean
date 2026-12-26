module

public import ANNSUedaBridge.PointedModelIsomorphism

/-! # ANNS IV.1.13. The reduced analytic subset and independence of the point neighborhood -/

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

namespace RedCpxSp

open ANM
variable {A B C : RedCpxSp} {x : A.X.space} {y : B.X.space} {z : C.X.space}

variable {R : LocRingSpC} {D : Set R.space}

/-- The canonical reduction of an analytic subset, including the case
of a nonreduced ambient complex space. -/
abbrev ofSubset (r : IsComplexSpace R) (h : AnalyticSubset R D) : RedCpxSp :=
  ofSpace (vanishing R D).object
    ((proposition_2_36 r).2 _ (theorem_2_163 r h))
    ((vanishing R D).reduced_iff.mpr fun p => vanishing_radical R D p.val)

abbrev subsetPoint (r : IsComplexSpace R) (h : AnalyticSubset R D)
    {p : R.space} (hp : p ∈ D) : (ofSubset r h).X.space :=
  (⟨p,(support_vanishing h).ge hp⟩ : (vanishing R D).base)

/-- The model Aₓ in the statement of Example IV.1.13. -/
abbrev subsetModel (r : IsComplexSpace R) (h : AnalyticSubset R D)
    {p : R.space} (hp : p ∈ D) : ANM :=
  (ofSubset r h).atPoint (subsetPoint r h hp)

abbrev openSpace (A : RedCpxSp) (U : Opens A.X.space) : RedCpxSp :=
  ofSpace (A.X.restrict U) (IdentityGluing.space_out (A.X.inclusion U) A.complex)
    (ReducedFunctions.reduced_open (A.X.inclusion U) A.reduced)

def fullOpen (R : LocRingSpC) : R.restrict ⊤ ≅ R where
  hom := R.inclusion ⊤
  inv := into (𝟙 R) (U:=⊤) (fun _ => trivial)
  hom_inv_id := by
    let := OpenLift.mono (R.inclusion ⊤)
    apply (cancel_mono (R.inclusion ⊤)).mp
    rw [Category.assoc,into_comp,Category.comp_id,Category.id_comp]
  inv_hom_id := into_comp _ _

/-- Choosing any smaller open neighborhood gives the same pointed germ. -/
theorem example_1_13_shrink (A : RedCpxSp) {x : A.X.space}
    (U : Opens A.X.space) (hx : x ∈ U) :
    ((A.openSpace U).atPoint ⟨x,hx⟩).space = (A.atPoint x).space := by
  apply (example_1_13_iso _ _).mpr
  exact ⟨⊤,U,trivial,hx,fullOpen (A.X.restrict U),rfl⟩

end RedCpxSp
end
end ANNS.ChapterIV