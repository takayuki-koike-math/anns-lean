import ANNSUedaBridge.AdicCoordinate
import ANNSUedaBridge.AdicStalkPoint
import ANNSUedaBridge.AdicHolCompletion

open Set TopologicalSpace CategoryTheory Opposite
open ANNS.ChapterII Ringed ANNS.ChapterIII ComplexGeometry AnalyticGeometry
open ANNS.ChapterIV.JetTopology
open FormalPrinciple.Change FormalPrinciple.Change.Tower
open scoped Classical
noncomputable section

section
open CommonDomain
example (c : ℂ) : Function.Injective (CommonDomain.compare c) := compare_injective c
example : poles ∉ (CommonDomain.compare 0).range := omitted
example : ¬ Function.Surjective (CommonDomain.compare 0) := remark_2_20.2
example (n : ℕ) :
    Nonempty (Jet (ideal 0) n ≃+* Jet (transverse 0) n) := each_finite 0 n
example : Limit (ideal 0) ≃+* PowerSeries (ANNS.HolomorphicGerm.O 0) := completion 0
example : ¬ IsPrecomplete (ideal 0) (formal.stalk 0) := not_precomplete
example {R : LocRingSpC} (J : DefiningIdeal R) {C : Set R.space} {p : C}
    (h : IsOpen ({p} : Set C)) :
    (Model.completed J C).presheaf.stalk p ≃+* Limit (J.atPoint p.val) :=
  Model.isolatedEquiv J h
end

section
open AnalyticLine ANNS.HolomorphicGerm
variable (c : ℂ) (k n : ℕ)

example : Limit (vanishing c) ≃+* PowerSeries ℂ := series c
example : Limit (vanishing c ^ 2) ≃+* PowerSeries ℂ := completed c 1
example : Jet (vanishing c) 0 ≃+* ℂ := reduced_zeroth c
example : Jet (vanishing c ^ 2) n ≃+* powerRing (2*(n+1)) := specified c 1 n
example (a : O c) : sameSeries c (of (vanishing c ^ 2) a) = of (vanishing c) a :=
  preserved c a
example (a : O c) : completed c k (of (marked c k) a) = taylor c a :=
  completed_of c k a
example : (extendedIdeal c k).map (completed c k).toRingHom = axis ^ (k+1) :=
  extended_completed c k
example : IsLocalRing.maximalIdeal Series = axis := intrinsic
example : ¬ Nonempty (Jet (vanishing c ^ 2) n ≃+* Jet (vanishing c) n) :=
  different_stages c n
example (h : 0 < k) :
    ¬ Nonempty (Jet (marked c k) n ≃+* Jet (IsLocalRing.maximalIdeal Series) n) :=
  inequivalent c k n h
example (d : ℂ) (l m : ℕ) :
    Nonempty (Jet (marked c k) n ≃+* Jet (marked d l) m) ↔
      (k+1)*(n+1) = (l+1)*(m+1) := finite_iso_iff c d k l n m
example : IsUnit (formalFactorial c k) := factorial_unit c k
example : formalFactorial c k ∉ (of (marked c k)).range :=
  factorial_not_representable c k
example : ∃ a : (O c)ˣ, take (marked c k) n a.val =
    level _ n (formalFactorial c k) := lift_unit _ (factorial_unit c k) n
end
end
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.Tower.top_power
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.Tower.separated
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.Tower.complete
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.Tower.ofEquiv
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.Tower.DenseMap
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.Tower.DenseMap.jet
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.Tower.DenseMap.jet_take
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.Tower.DenseMap.commutes
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.Tower.DenseMap.jet_injective
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.Tower.DenseMap.jet_surjective
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.Tower.DenseMap.jetEquiv
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.Tower.DenseMap.onLimit
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.Tower.DenseMap.at_level
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.Tower.DenseMap.bijective
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.Tower.DenseMap.limitEquiv
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.Tower.DenseMap.completion
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.Tower.DenseMap.of_completion
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.Tower.DenseMap.finite
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.Tower.DenseMap.completion_of
#print axioms ANNS.ChapterIV.JetTopology.AnalyticLine.vanishing
#print axioms ANNS.ChapterIV.JetTopology.AnalyticLine.Series
#print axioms ANNS.ChapterIV.JetTopology.AnalyticLine.axis
#print axioms ANNS.ChapterIV.JetTopology.AnalyticLine.order_filter
#print axioms ANNS.ChapterIV.JetTopology.AnalyticLine.polynomial_converges
#print axioms ANNS.ChapterIV.JetTopology.AnalyticLine.dense
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.Tower.index
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.Tower.index_succ
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.Tower.stage_pow
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.Tower.power_refines
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.Tower.refines_power
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.Tower.powerEquiv
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.Tower.power_of
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.Tower.reindex
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.Tower.reindex_take
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.Tower.power_level
#print axioms ANNS.ChapterIV.JetTopology.AnalyticLine.marked
#print axioms ANNS.ChapterIV.JetTopology.AnalyticLine.series
#print axioms ANNS.ChapterIV.JetTopology.AnalyticLine.completed
#print axioms ANNS.ChapterIV.JetTopology.AnalyticLine.series_of
#print axioms ANNS.ChapterIV.JetTopology.AnalyticLine.completed_of
#print axioms ANNS.ChapterIV.JetTopology.AnalyticLine.finite
#print axioms ANNS.ChapterIV.JetTopology.AnalyticLine.finite_of
#print axioms ANNS.ChapterIV.JetTopology.AnalyticLine.completed_level
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.Tower.nilpotent_power
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.Tower.no_equiv
#print axioms ANNS.ChapterIV.JetTopology.AnalyticLine.axis_prime
#print axioms ANNS.ChapterIV.JetTopology.AnalyticLine.variable_nilpotent
#print axioms ANNS.ChapterIV.JetTopology.AnalyticLine.variable_survives
#print axioms ANNS.ChapterIV.JetTopology.AnalyticLine.distinguish
#print axioms ANNS.ChapterIV.JetTopology.AnalyticLine.iso_iff
#print axioms ANNS.ChapterIV.JetTopology.AnalyticLine.finite_iso_iff
#print axioms ANNS.ChapterIV.JetTopology.AnalyticLine.intrinsic
#print axioms ANNS.ChapterIV.JetTopology.AnalyticLine.extended
#print axioms ANNS.ChapterIV.JetTopology.AnalyticLine.extendedIdeal
#print axioms ANNS.ChapterIV.JetTopology.AnalyticLine.extended_completed
#print axioms ANNS.ChapterIV.JetTopology.AnalyticLine.reduced_extended
#print axioms ANNS.ChapterIV.JetTopology.AnalyticLine.zeroth
#print axioms ANNS.ChapterIV.JetTopology.AnalyticLine.reduced_zeroth
#print axioms ANNS.ChapterIV.JetTopology.AnalyticLine.different_stages
#print axioms ANNS.ChapterIV.JetTopology.AnalyticLine.factorial_not_taylor
#print axioms ANNS.ChapterIV.JetTopology.AnalyticLine.formalFactorial
#print axioms ANNS.ChapterIV.JetTopology.AnalyticLine.factorial_unit
#print axioms ANNS.ChapterIV.JetTopology.AnalyticLine.factorial_not_representable
#print axioms ANNS.ChapterIV.JetTopology.AnalyticLine.finite_units
#print axioms ANNS.ChapterIV.JetTopology.AnalyticLine.formal_nonanalytic
#print axioms ANNS.ChapterIV.JetTopology.AnalyticLine.constant_of_finite
#print axioms ANNS.ChapterIV.JetTopology.AnalyticLine.unit_of_match
#print axioms ANNS.ChapterIV.JetTopology.AnalyticLine.lift_unit
#print axioms ANNS.ChapterIV.JetTopology.AnalyticLine.example_2_22
#print axioms ANNS.ChapterIV.JetTopology.AnalyticLine.powerRing
#print axioms ANNS.ChapterIV.JetTopology.AnalyticLine.axisPosition
#print axioms ANNS.ChapterIV.JetTopology.AnalyticLine.specified
#print axioms ANNS.ChapterIV.JetTopology.AnalyticLine.intrinsicJet
#print axioms ANNS.ChapterIV.JetTopology.AnalyticLine.inequivalent
#print axioms ANNS.ChapterIV.JetTopology.AnalyticLine.sameSeries
#print axioms ANNS.ChapterIV.JetTopology.AnalyticLine.preserved
#print axioms ANNS.ChapterIV.JetTopology.AnalyticLine.example_2_24
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.Evaluation
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.Evaluation.cone
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.Evaluation.hom
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.Evaluation.formula
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.Model.pointRead
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.Model.value
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.Model.value_germ
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.Model.isolated_injective
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.Model.isolated_surjective
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.Model.isolatedEquiv
#print axioms ANNS.ChapterIV.JetTopology.CommonDomain.extZero
#print axioms ANNS.ChapterIV.JetTopology.CommonDomain.ext_eq
#print axioms ANNS.ChapterIV.JetTopology.CommonDomain.analytic
#print axioms ANNS.ChapterIV.JetTopology.CommonDomain.hol
#print axioms ANNS.ChapterIV.JetTopology.CommonDomain.Hol
#print axioms ANNS.ChapterIV.JetTopology.CommonDomain.represented
#print axioms ANNS.ChapterIV.JetTopology.CommonDomain.sectionOf
#print axioms ANNS.ChapterIV.JetTopology.CommonDomain.restrict
#print axioms ANNS.ChapterIV.JetTopology.CommonDomain.toGerm
#print axioms ANNS.ChapterIV.JetTopology.CommonDomain.germ_restrict
#print axioms ANNS.ChapterIV.JetTopology.CommonDomain.germ_section
#print axioms ANNS.ChapterIV.JetTopology.CommonDomain.determined
#print axioms ANNS.ChapterIV.JetTopology.CommonDomain.formal
#print axioms ANNS.ChapterIV.JetTopology.CommonDomain.evaluation
#print axioms ANNS.ChapterIV.JetTopology.CommonDomain.compare
#print axioms ANNS.ChapterIV.JetTopology.CommonDomain.compare_germ
#print axioms ANNS.ChapterIV.JetTopology.CommonDomain.disc
#print axioms ANNS.ChapterIV.JetTopology.CommonDomain.compare_injective
#print axioms ANNS.ChapterIV.JetTopology.CommonDomain.common_iff
#print axioms ANNS.ChapterIV.JetTopology.CommonDomain.denominator
#print axioms ANNS.ChapterIV.JetTopology.CommonDomain.denominator_regular
#print axioms ANNS.ChapterIV.JetTopology.CommonDomain.inverse_regular
#print axioms ANNS.ChapterIV.JetTopology.CommonDomain.inverseGerm
#print axioms ANNS.ChapterIV.JetTopology.CommonDomain.no_disc
#print axioms ANNS.ChapterIV.JetTopology.CommonDomain.poles
#print axioms ANNS.ChapterIV.JetTopology.CommonDomain.coeff_zero
#print axioms ANNS.ChapterIV.JetTopology.CommonDomain.coeff_positive
#print axioms ANNS.ChapterIV.JetTopology.CommonDomain.enters
#print axioms ANNS.ChapterIV.JetTopology.CommonDomain.omitted
#print axioms ANNS.ChapterIV.JetTopology.CommonDomain.remark_2_20
#print axioms ANNS.ChapterIV.JetTopology.CommonDomain.regular
#print axioms ANNS.ChapterIV.JetTopology.CommonDomain.unpack
#print axioms ANNS.ChapterIV.JetTopology.CommonDomain.underlying
#print axioms ANNS.ChapterIV.JetTopology.CommonDomain.sheaf
#print axioms ANNS.ChapterIV.JetTopology.CommonDomain.one_domain
#print axioms ANNS.ChapterIV.JetTopology.CommonDomain.finite_domain
#print axioms ANNS.ChapterIV.JetTopology.CommonDomain.transverse
#print axioms ANNS.ChapterIV.JetTopology.CommonDomain.approximate
#print axioms ANNS.ChapterIV.JetTopology.CommonDomain.localMap
#print axioms ANNS.ChapterIV.JetTopology.CommonDomain.w
#print axioms ANNS.ChapterIV.JetTopology.CommonDomain.ideal
#print axioms ANNS.ChapterIV.JetTopology.CommonDomain.compare_w
#print axioms ANNS.ChapterIV.JetTopology.CommonDomain.local_w
#print axioms ANNS.ChapterIV.JetTopology.CommonDomain.reflect
#print axioms ANNS.ChapterIV.JetTopology.CommonDomain.orders
#print axioms ANNS.ChapterIV.JetTopology.CommonDomain.dense
#print axioms ANNS.ChapterIV.JetTopology.CommonDomain.transverse_complete
#print axioms ANNS.ChapterIV.JetTopology.CommonDomain.completion
#print axioms ANNS.ChapterIV.JetTopology.CommonDomain.completion_of
#print axioms ANNS.ChapterIV.JetTopology.CommonDomain.each_finite
#print axioms ANNS.ChapterIV.JetTopology.CommonDomain.separated
#print axioms ANNS.ChapterIV.JetTopology.CommonDomain.not_complete
#print axioms ANNS.ChapterIV.JetTopology.CommonDomain.not_precomplete
