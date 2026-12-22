import ANNSUedaBridge.FiniteJetPlaneExample

open Set TopologicalSpace CategoryTheory Opposite
open ANNS.ChapterII Ringed ANNS.ChapterIII ComplexGeometry AnalyticGeometry
open ANNS.ChapterIV.JetTopology
open FormalPrinciple.Change FormalPrinciple.Change.Tower
open scoped Classical
noncomputable section


open JetStage CategoryTheory.Limits
section General
variable {R : LocRingSpC} (J : DefiningIdeal R) (C : Set R.space) (p : C)
variable {m n : ℕ} (h : m ≤ n)
example : IsLimit (JetStage.cone J C) := JetStage.isLimit J C
example : Model.completed J C ≅ limit (diagram J C) := completionIso J C
example (r : IsComplexSpace R) (hj : J.IsCoherent) :
    IsComplexSpace (thick J n).object := jet_complex r hj n
example : (thick J n).support = J.support := thick_support J n
example : sheaf J n (thick J n).support ≅ (thick J n).sheaf := quotientSheaf J n
example :
    (TopCat.Sheaf.pushforward CommRingCat (sameCenter (R:=R) (thick_support J n))).obj
      (thick J n).sheaf ≅ sheaf J n J.support := onSupport J n
example (h : m ≤ n) : ClosedEmbedding.Presentation (JetStage.inclusion J h) :=
  closed_inclusion J h
example (h : m ≤ n) : JetStage.inclusion J h ≫ (thick J n).inclusionMap =
    (thick J m).inclusionMap := inclusion_over J h
example (h : m ≤ n) (q : J.base) (a : Jet (J.atPoint q.val) n) :
    pullAt (JetStage.inclusion J h) (centerPoint_map J h q) (analyticStalk J n q a) =
      analyticStalk J m q (lower _ h a) := induced_truncation J h q a
example : (JetStage.presheaf J n C).stalk p ≃+* Jet (J.atPoint p.val) n := stalkEquiv J n p
example (a : (Model.presheaf J C).stalk p) :
    stalkEquiv J n p (atStalk J n p a) = level _ n ((Model.value J p).hom a) :=
  compare_finite J n p a
example : Function.Surjective (atStalk J n p) := projection_surjective J n p
example : IsLimit (ringCone J p) := ringLimit J p
example (a : (Model.presheaf J C).stalk p) :
    germComparison J p a = (Model.value J p).hom a := germComparison_apply J p a
example : PreservesLimit (diagram J C) (stalks (R:=R) p) ↔
    Function.Bijective (Model.value J p).hom := preserves_iff J p
example (u : IsOpen ({p} : Set C)) :
    PreservesLimit (diagram J C) (stalks (R:=R) p) := preserves_isolated J p u
end General

section Plane
open Cylinder.Plane
example : ¬ PreservesLimit (diagram J Y) (stalks (R:=R) (axis 0)) :=
  not_preserves_jet_limit
example : Function.Injective (germComparison J (axis 0)) := plane_comparison.1
example : ¬ Function.Surjective (germComparison J (axis 0)) := plane_comparison.2
example (n : ℕ) : ∃ a : Stalk 0, atStalk J n (axis 0) a = finiteGerm n :=
  all_finite_not_joint.1 n
example : ¬ ∃ a : Stalk 0, ∀ n, atStalk J n (axis 0) a = finiteGerm n :=
  all_finite_not_joint.2
end Plane
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.JetStage.Fiber
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.JetStage.Family
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.JetStage.Regular
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.JetStage.predicate
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.JetStage.reg_add
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.JetStage.reg_mul
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.JetStage.sections
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.JetStage.Sec
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.JetStage.restrict
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.JetStage.presheaf
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.JetStage.sheaf
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.JetStage.fromOpen
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.JetStage.truncate
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.JetStage.truncate_analytic
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.JetStage.recut
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.JetStage.recut_truncate
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.JetStage.recut_self
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.JetStage.recut_comp
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.JetStage.transition
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.JetStage.diagram
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.JetStage.projection
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.JetStage.cone
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.JetStage.atOrder
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.JetStage.atOrder_compatible
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.JetStage.asFamily
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.JetStage.family_regular
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.JetStage.jointly_injective
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.JetStage.liftRing
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.JetStage.at_lift
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.JetStage.lift
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.JetStage.lift_projection
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.JetStage.lift_unique
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.JetStage.isLimit
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.JetStage.completionIso
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.JetStage.powerIdeal
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.JetStage.power_at
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.JetStage.nearby_power
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.JetStage.congruence
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.JetStage.locally_equal
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.JetStage.pointRead
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.JetStage.value
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.JetStage.value_germ
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.JetStage.value_injective
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.JetStage.value_onto
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.JetStage.stalkEquiv
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.JetStage.atStalk
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.JetStage.atStalk_germ
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.JetStage.compare_finite
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.JetStage.analytic_projection
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.JetStage.projection_surjective
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.JetStage.canonical_characterization
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.JetStage.generators_power
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.JetStage.finite_power
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.JetStage.coherent_power
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.JetStage.jet_complex
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.JetStage.thick
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.JetStage.thick_support
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.JetStage.coincide
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.JetStage.coincide_proj
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.JetStage.regular_iff
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.JetStage.quotientSections
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.JetStage.quotient_from_open
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.JetStage.quotientPresheaf
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.JetStage.quotientSheaf
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.JetStage.sameCenter
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.JetStage.transport
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.JetStage.onSupport
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.JetStage.vanishes
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.JetStage.inclusion
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.JetStage.inclusion_over
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.JetStage.inclusion_id
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.JetStage.inclusion_comp
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.JetStage.inclusion_base
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.JetStage.closed_inclusion
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.JetStage.spaces
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.JetStage.pullAt
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.JetStage.pullAt_comp
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.JetStage.pullAt_id
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.JetStage.pullAt_local
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.JetStage.pullAt_germ
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.JetStage.centerPoint
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.JetStage.centerPoint_map
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.JetStage.analyticStalk
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.JetStage.induced_truncation
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.JetStage.transition_value
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.JetStage.transitions_agree
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.JetStage.stalks
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.JetStage.finiteStalks
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.JetStage.evaluation
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.JetStage.read_evaluation
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.JetStage.eval_transition
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.JetStage.ringCone
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.JetStage.readAt
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.JetStage.readAt_compatible
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.JetStage.completeReading
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.JetStage.read_component
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.JetStage.complete_unique
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.JetStage.ringLimit
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.JetStage.imageCone
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.JetStage.comparison
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.JetStage.germComparison
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.JetStage.germComparison_apply
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.JetStage.preserves_iff
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.JetStage.preserves_isolated
#print axioms ANNS.ChapterIV.JetTopology.Cylinder.Plane.plane_comparison
#print axioms ANNS.ChapterIV.JetTopology.Cylinder.Plane.not_preserves_jet_limit
#print axioms ANNS.ChapterIV.JetTopology.Cylinder.Plane.finiteGerm
#print axioms ANNS.ChapterIV.JetTopology.Cylinder.Plane.finiteGerm_compatible
#print axioms ANNS.ChapterIV.JetTopology.Cylinder.Plane.all_finite_not_joint
