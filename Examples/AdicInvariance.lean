import ANNSUedaBridge.AdicFrameIndependence
open Set TopologicalSpace CategoryTheory Opposite Filter Topology
open ANNS.ChapterII Ringed ANNS.ChapterIII ComplexGeometry AnalyticGeometry
open Coherence ThickModel QuotientCoherence
open ANNS.ChapterIV.JetTopology.FormalPrinciple
open Exceptional Contraction Exhaustion Plurisubharmonic.Space
open scoped Classical
noncomputable section

section
open Change Change.Model
variable {R : LocRingSpC} {J D : DefiningIdeal R} (p : IsComplexSpace R)
    (hj : J.IsCoherent) (hd : D.IsCoherent) (e : J.support = D.support)
include p hj hd e

example : completed J J.support ≅ completed D J.support := proposition_2_23 p hj hd e _

example {C : Set R.space} {U : Opens C} {B : Opens R.space}
    (t : ∀ y : U,y.val.val ∈ B) (s : Ringed.Sections R.space B) :
    (proposition_2_23 p hj hd e C).hom.hom.app (op U) (fromOpen J t s) = fromOpen D t s :=
  proposition_2_23_over p hj hd e t s

example (x : R.space) : ∃ n : ℕ, ∀ᶠ y in 𝓝 x,(J.atPoint y)^n ≤ D.atPoint y :=
  at_point p hj.1 hd.1 e.ge x

example (k : IsCompact D.support) : ∃ n : ℕ, 0 < n ∧
    ∀ x : R.space,(J.atPoint x)^n ≤ D.atPoint x :=
  uniform p hj.1 hd.1 e.ge k
end

variable {X : Type} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
    {L : ComplexGeometry.Atlas X} {J D : DefiningIdeal L.object}
    {W : Opens X} {M N : Bundle.Sheaf L W}
section
variable (s : StronglyOneConvex (example_2_31_i L.manifold))
    (z : J.support = compactLocus L.object) (h : J.support ⊆ (W : Set X))
include s z h

example (u : Bundle.FormalIso N M J) :
    ∃ V : Opens W, J.support ⊆ (ANNS.ChapterIV.JetTopology.RossiTest.spread V : Set X) ∧
      Nonempty (N.over V ≅ M.over V) := Bundle.formal_uniqueness s z h u

example (m : Modules.Invertible M) (n : Modules.Invertible N) :
    Bundle.IsoNear N M J.support ↔ Bundle.FormalIso N M J :=
  Bundle.isomorphic_iff_formal s z h m n
end

variable (hj : J.IsCoherent) (hd : D.IsCoherent) (e : J.support = D.support)
include hj hd e
example {I : Type} (P : Transition L I) : P.Completed J ≃ P.Completed D :=
  frameEquiv hj hd e P

example : Transition.FPLB J ↔ Transition.FPLB D := remark_6_3 hj hd e
example : Bundle.FormallyTrivial M J ↔ Bundle.FormallyTrivial M D :=
  Bundle.trivial_independent hj hd e
example : Bundle.FormalIso N M J ↔ Bundle.FormalIso N M D :=
  Bundle.iso_independent hj hd e
end

#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Transition.difference
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Transition.covers_difference
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Transition.difference_formula
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Compare.coord
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Compare.coord_apply
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Compare.maps
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Compare.iso
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Bundle.left
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Bundle.right
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Bundle.match_units
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Bundle.comparison
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Bundle.IsoNear
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Bundle.comparison_of_trivial
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Coordinates.act
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Coordinates.natural
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Coordinates.inverse
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Coordinates.value
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Coordinates.res
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Coordinates.cancels
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Coordinates.change_frame
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Bundle.Scalar.place
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Bundle.Scalar.read
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Bundle.Scalar.present
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Bundle.Scalar.pt_value
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Bundle.Scalar.ne
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Bundle.Scalar.law
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Bundle.sectionOfIso
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Bundle.complete_of_iso
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Bundle.FormalIso
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Bundle.iso_of_completion
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Bundle.compare_iff
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Bundle.isomorphic_iff
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Bundle.formal_uniqueness
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Bundle.isomorphic_iff_formal
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Bundle.same_support
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.power_near
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.at_point
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.uniform
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.uniform_powers
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.Tower.Jet
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.Tower.take
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.Tower.factor
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.Tower.lower
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.Tower.through
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.Tower.limitRing
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.Tower.Limit
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.Tower.level
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.Tower.compat
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.Tower.ext
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.Tower.of
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.Tower.Refines
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.Tower.any_level
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.Tower.at_level
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.Tower.formula
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.Tower.compatible
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.Tower.changeRing
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.Tower.project
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.Tower.change_of
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.Tower.cancel
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.Tower.compare
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.Model.Fiber
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.Model.Family
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.Model.Regular
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.Model.predicate
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.Model.reg_add
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.Model.reg_mul
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.Model.sections
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.Model.Sec
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.Model.restrict
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.Model.presheaf
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.Model.completed
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.Model.fromOpen
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.Model.Finer
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.Model.power
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.Model.refines
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.Model.valid
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.Model.convert
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.Model.convert_open
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.Model.convert_restrict
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.Model.invert
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.Model.compareSec
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.Model.comparePresheaf
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.Model.iso
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.Model.finer
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.Model.proposition_2_23
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.Model.proposition_2_23_over
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Transition.Completed.entries
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Transition.Completed.law
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Transition.Completed.inverse
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Transition.Completed.entryUnit
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Transition.Completed.transferUnit
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Transition.Completed.transfer_formula
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Transition.Completed.transfer_glue
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Transition.Completed.transferFrame
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Transition.Completed.transfer
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Transition.Completed.ext_values
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Transition.Completed.back
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Transition.Completed.equiv
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.frameEquiv
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.change_fplb
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.remark_6_3
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Bundle.trivial_independent
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Bundle.iso_independent
