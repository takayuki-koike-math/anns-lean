import ANNSUedaBridge.UedaReducedDivisor
import ANNSUedaBridge.UedaUnitaryCriterion
import ANNSUedaBridge.FormalFactorialRadius
open Set TopologicalSpace CategoryTheory Opposite
open ANNS.ChapterII Ringed ANNS.ChapterIII ComplexGeometry AnalyticGeometry
open ANNS.ChapterIV.JetTopology
open scoped Classical
noncomputable section

section
open LinearTube.PowerGerm
example : IsUnit factorialSeries := isUnit_factorialSeries
example : factorialUnit.val ∉ range (seriesOf (show 0 < 1 by decide)) :=
  example_6_4 _
example (w : ℂ) (h : w ≠ 0) :
    ¬ Summable (fun n : ℕ => PowerSeries.coeff n factorialSeries * w ^ n) :=
  mt (summable_factorial_iff w).mp h
end

open ComparisonLine
variable {T R : LocRingSpC} {f : T ⟶ R}
    {U : Opens R.space} (L : ComparisonLine.Inv R)

section
variable [CompactSpace T.space] (i : Function.Injective f.val.base)
include i

example (r : IsComplexSpace R) (t : unitaryLine (back f L)) :
    Nonempty (Extends f L) :=
  extension_exists r i L t

example (h : IsComplexSpace T) (r : IsComplexSpace R) (t : unitaryLine (back f L))
    (a b : Extends f L) :
    ∃ (W : Opens R.space) (_ : base f ⊆ (W : Set R.space)) (j : W ≤ a.V) (k : W ≤ b.V),
      Nonempty ((back (nest j) (ExtensionLine.tensorDual L a)).val ≅
        (back (nest k) (ExtensionLine.tensorDual L b)).val) :=
  unique_sheaf r h i L t a b

variable [T3Space R.space] (h : IsComplexSpace T)
include h

example : flatGerms f ≃+ PhaseRange T := flatEquiv h i

example (t : unitaryLine (back f L)) (a : Extends f L) :
    germ a.contains (cl (ExtensionLine.tensorDual L a)) =
      definition_6_5 h i (globalInput L t) :=
  ExtensionLine.formula_301 L h i a t

example (p : eligible f) : onCenter f (definition_6_5 h i p) = 0 :=
  center_trivial h i p

example (p : eligible f) : definition_6_5 h i p = 0 ↔ p.val ∈ flatGerms f :=
  trivial_iff h i p

example : eligible f ≃+ (onCenter f).ker × PhaseRange T := decomposition h i

example (u : base f ⊆ (U : Set R.space)) (M : ComparisonLine.Inv (R.restrict U))
    (t : unitaryLine (centerLine u M)) :
    definition_6_5 h i (input u M t) = 0 ↔
      ∃ (V : Opens R.space) (_ : base f ⊆ (V : Set R.space)) (j : V ≤ U),
        unitaryLine (back (nest j) M) := ueda_trivial_iff h i u M t
end

example (a : Extends f L) :
    Nonempty ((back (core f a.contains) (ExtensionLine.tensorDual L a)).val ≅ (neutral T).val) :=
  ExtensionLine.tensor_center L a

example (r : IsComplexSpace R) (J : DefiningIdeal R) (k : IsCompact J.support)
    (M : ComparisonLine.Inv J.object) (t : unitaryLine M) :
    Nonempty (ExtensionLine J.inclusionMap (cl M)) := closed_extension r J k M t

section
variable {X Y : TopCat.{0}} {A : ComplexGeometry.Atlas X} {B : ComplexGeometry.Atlas Y}
    {F : Y → X} [T2Space X] [SecondCountableTopology X] (a : A.Pure 2) (b : B.Pure 1)
    {D : Weil.Divisor A.object}

example (d : Intersection.Reduced D) (m : B.Immersion A F)
    (reg : ∀ y,F y ∈ Reduction.regularPart A.object (Weil.support D)) :
    Nonempty ((back (Atlas.morphism m.regular) (divisorModule D)).val ≅
      (normalOf a b d m reg).sheaf) := divisor_normal a b d m reg
end
end
#print axioms ANNS.ChapterIV.JetTopology.LinearTube.PowerGerm.factorialSeries
#print axioms ANNS.ChapterIV.JetTopology.LinearTube.PowerGerm.coeff_factorialSeries
#print axioms ANNS.ChapterIV.JetTopology.LinearTube.PowerGerm.constant_factorialSeries
#print axioms ANNS.ChapterIV.JetTopology.LinearTube.PowerGerm.isUnit_factorialSeries
#print axioms ANNS.ChapterIV.JetTopology.LinearTube.PowerGerm.factorialUnit
#print axioms ANNS.ChapterIV.JetTopology.LinearTube.PowerGerm.factorialUnit_coeff
#print axioms ANNS.ChapterIV.JetTopology.LinearTube.PowerGerm.seriesOf
#print axioms ANNS.ChapterIV.JetTopology.LinearTube.PowerGerm.seriesOf_injective
#print axioms ANNS.ChapterIV.JetTopology.LinearTube.PowerGerm.example_6_4
#print axioms ANNS.ChapterIV.JetTopology.ComparisonLine.Phase
#print axioms ANNS.ChapterIV.JetTopology.ComparisonLine.Over
#print axioms ANNS.ChapterIV.JetTopology.ComparisonLine.restrict
#print axioms ANNS.ChapterIV.JetTopology.ComparisonLine.restrict_trans
#print axioms ANNS.ChapterIV.JetTopology.ComparisonLine.restrict_refl
#print axioms ANNS.ChapterIV.JetTopology.ComparisonLine.restrict_cech
#print axioms ANNS.ChapterIV.JetTopology.ComparisonLine.extension
#print axioms ANNS.ChapterIV.JetTopology.ComparisonLine.agree
#print axioms ANNS.ChapterIV.JetTopology.ComparisonLine.pull_constant
#print axioms ANNS.ChapterIV.JetTopology.ComparisonLine.via
#print axioms ANNS.ChapterIV.JetTopology.ComparisonLine.under
#print axioms ANNS.ChapterIV.JetTopology.ComparisonLine.scalar_compatible
#print axioms ANNS.ChapterIV.JetTopology.ComparisonLine.constant_square
#print axioms ANNS.ChapterIV.JetTopology.ComparisonLine.natural
#print axioms ANNS.ChapterIV.JetTopology.ComparisonLine.Pic
#print axioms ANNS.ChapterIV.JetTopology.ComparisonLine.pull
#print axioms ANNS.ChapterIV.JetTopology.ComparisonLine.pull_comp
#print axioms ANNS.ChapterIV.JetTopology.ComparisonLine.pull_id
#print axioms ANNS.ChapterIV.JetTopology.ComparisonLine.core
#print axioms ANNS.ChapterIV.JetTopology.ComparisonLine.core_comp
#print axioms ANNS.ChapterIV.JetTopology.ComparisonLine.core_apply
#print axioms ANNS.ChapterIV.JetTopology.ComparisonLine.nest
#print axioms ANNS.ChapterIV.JetTopology.ComparisonLine.nest_comp
#print axioms ANNS.ChapterIV.JetTopology.ComparisonLine.nest_apply
#print axioms ANNS.ChapterIV.JetTopology.ComparisonLine.nest_trans
#print axioms ANNS.ChapterIV.JetTopology.ComparisonLine.nest_refl
#print axioms ANNS.ChapterIV.JetTopology.ComparisonLine.Ph
#print axioms ANNS.ChapterIV.JetTopology.ComparisonLine.Class
#print axioms ANNS.ChapterIV.JetTopology.ComparisonLine.base
#print axioms ANNS.ChapterIV.JetTopology.ComparisonLine.nest_phase
#print axioms ANNS.ChapterIV.JetTopology.ComparisonLine.fromCenter
#print axioms ANNS.ChapterIV.JetTopology.ComparisonLine.core_phase
#print axioms ANNS.ChapterIV.JetTopology.ComparisonLine.Lift
#print axioms ANNS.ChapterIV.JetTopology.ComparisonLine.pointmap
#print axioms ANNS.ChapterIV.JetTopology.ComparisonLine.pointmap_continuous
#print axioms ANNS.ChapterIV.JetTopology.ComparisonLine.base_compact
#print axioms ANNS.ChapterIV.JetTopology.ComparisonLine.identify
#print axioms ANNS.ChapterIV.JetTopology.ComparisonLine.identify_apply
#print axioms ANNS.ChapterIV.JetTopology.ComparisonLine.lift_exists
#print axioms ANNS.ChapterIV.JetTopology.ComparisonLine.lift_invertible
#print axioms ANNS.ChapterIV.JetTopology.ComparisonLine.Lift.restricts
#print axioms ANNS.ChapterIV.JetTopology.ComparisonLine.Lift.unique
#print axioms ANNS.ChapterIV.JetTopology.ComparisonLine.Lift.holomorphic
#print axioms ANNS.ChapterIV.JetTopology.ComparisonLine.Region
#print axioms ANNS.ChapterIV.JetTopology.ComparisonLine.system
#print axioms ANNS.ChapterIV.JetTopology.ComparisonLine.Germ
#print axioms ANNS.ChapterIV.JetTopology.ComparisonLine.germ
#print axioms ANNS.ChapterIV.JetTopology.ComparisonLine.preserves
#print axioms ANNS.ChapterIV.JetTopology.ComparisonLine.represented
#print axioms ANNS.ChapterIV.JetTopology.ComparisonLine.germ_eq
#print axioms ANNS.ChapterIV.JetTopology.ComparisonLine.germ_shrink
#print axioms ANNS.ChapterIV.JetTopology.ComparisonLine.core_nest
#print axioms ANNS.ChapterIV.JetTopology.ComparisonLine.toCenter
#print axioms ANNS.ChapterIV.JetTopology.ComparisonLine.onCenter
#print axioms ANNS.ChapterIV.JetTopology.ComparisonLine.germ_center
#print axioms ANNS.ChapterIV.JetTopology.ComparisonLine.Lift.value
#print axioms ANNS.ChapterIV.JetTopology.ComparisonLine.Lift.center
#print axioms ANNS.ChapterIV.JetTopology.ComparisonLine.Lift.unique_value
#print axioms ANNS.ChapterIV.JetTopology.ComparisonLine.flatGerms
#print axioms ANNS.ChapterIV.JetTopology.ComparisonLine.flat_iff
#print axioms ANNS.ChapterIV.JetTopology.ComparisonLine.Lift.flat_value
#print axioms ANNS.ChapterIV.JetTopology.ComparisonLine.PhaseRange
#print axioms ANNS.ChapterIV.JetTopology.ComparisonLine.flat_maps
#print axioms ANNS.ChapterIV.JetTopology.ComparisonLine.flatRestriction
#print axioms ANNS.ChapterIV.JetTopology.ComparisonLine.flat_surjective
#print axioms ANNS.ChapterIV.JetTopology.ComparisonLine.flat_injective
#print axioms ANNS.ChapterIV.JetTopology.ComparisonLine.flatEquiv
#print axioms ANNS.ChapterIV.JetTopology.ComparisonLine.flatEquiv_apply
#print axioms ANNS.ChapterIV.JetTopology.ComparisonLine.eligible
#print axioms ANNS.ChapterIV.JetTopology.ComparisonLine.traceToPhase
#print axioms ANNS.ChapterIV.JetTopology.ComparisonLine.extend
#print axioms ANNS.ChapterIV.JetTopology.ComparisonLine.extend_flat
#print axioms ANNS.ChapterIV.JetTopology.ComparisonLine.extend_restrict
#print axioms ANNS.ChapterIV.JetTopology.ComparisonLine.extend_of_lift
#print axioms ANNS.ChapterIV.JetTopology.ComparisonLine.definition_6_5
#print axioms ANNS.ChapterIV.JetTopology.ComparisonLine.comparison_formula
#print axioms ANNS.ChapterIV.JetTopology.ComparisonLine.center_trivial
#print axioms ANNS.ChapterIV.JetTopology.ComparisonLine.independent
#print axioms ANNS.ChapterIV.JetTopology.ComparisonLine.trivial_iff
#print axioms ANNS.ChapterIV.JetTopology.ComparisonLine.Inv
#print axioms ANNS.ChapterIV.JetTopology.ComparisonLine.cl
#print axioms ANNS.ChapterIV.JetTopology.ComparisonLine.exists_line
#print axioms ANNS.ChapterIV.JetTopology.ComparisonLine.back
#print axioms ANNS.ChapterIV.JetTopology.ComparisonLine.pull_cl
#print axioms ANNS.ChapterIV.JetTopology.ComparisonLine.difference
#print axioms ANNS.ChapterIV.JetTopology.ComparisonLine.cl_difference
#print axioms ANNS.ChapterIV.JetTopology.ComparisonLine.neutral
#print axioms ANNS.ChapterIV.JetTopology.ComparisonLine.trivial
#print axioms ANNS.ChapterIV.JetTopology.ComparisonLine.germ_iso
#print axioms ANNS.ChapterIV.JetTopology.ComparisonLine.unitaryLine
#print axioms ANNS.ChapterIV.JetTopology.ComparisonLine.unitary_iff
#print axioms ANNS.ChapterIV.JetTopology.ComparisonLine.ExtensionLine
#print axioms ANNS.ChapterIV.JetTopology.ComparisonLine.extension_line
#print axioms ANNS.ChapterIV.JetTopology.ComparisonLine.ExtensionLine.asLift
#print axioms ANNS.ChapterIV.JetTopology.ComparisonLine.ExtensionLine.value
#print axioms ANNS.ChapterIV.JetTopology.ComparisonLine.ExtensionLine.isomorphic
#print axioms ANNS.ChapterIV.JetTopology.ComparisonLine.centerLine
#print axioms ANNS.ChapterIV.JetTopology.ComparisonLine.germ_line_center
#print axioms ANNS.ChapterIV.JetTopology.ComparisonLine.eligible_iff
#print axioms ANNS.ChapterIV.JetTopology.ComparisonLine.input
#print axioms ANNS.ChapterIV.JetTopology.ComparisonLine.ExtensionLine.domain
#print axioms ANNS.ChapterIV.JetTopology.ComparisonLine.ExtensionLine.inside
#print axioms ANNS.ChapterIV.JetTopology.ComparisonLine.ExtensionLine.comparison
#print axioms ANNS.ChapterIV.JetTopology.ComparisonLine.ExtensionLine.formula
#print axioms ANNS.ChapterIV.JetTopology.ComparisonLine.ExtensionLine.center_iso
#print axioms ANNS.ChapterIV.JetTopology.ComparisonLine.comparison_of
#print axioms ANNS.ChapterIV.JetTopology.ComparisonLine.sheaf_formula
#print axioms ANNS.ChapterIV.JetTopology.ComparisonLine.sheaf_independent
#print axioms ANNS.ChapterIV.JetTopology.ComparisonLine.full
#print axioms ANNS.ChapterIV.JetTopology.ComparisonLine.full_center
#print axioms ANNS.ChapterIV.JetTopology.ComparisonLine.full_eligible
#print axioms ANNS.ChapterIV.JetTopology.ComparisonLine.ambient_regular
#print axioms ANNS.ChapterIV.JetTopology.ComparisonLine.closed_extension
#print axioms ANNS.ChapterIV.JetTopology.ComparisonLine.closed_unique
#print axioms ANNS.ChapterIV.JetTopology.ComparisonLine.centerClass
#print axioms ANNS.ChapterIV.JetTopology.ComparisonLine.globalInput
#print axioms ANNS.ChapterIV.JetTopology.ComparisonLine.ExtensionLine.tensorDual
#print axioms ANNS.ChapterIV.JetTopology.ComparisonLine.ExtensionLine.tensor_class
#print axioms ANNS.ChapterIV.JetTopology.ComparisonLine.ExtensionLine.tensor_center
#print axioms ANNS.ChapterIV.JetTopology.ComparisonLine.ExtensionLine.from_full
#print axioms ANNS.ChapterIV.JetTopology.ComparisonLine.ExtensionLine.formula_301
#print axioms ANNS.ChapterIV.JetTopology.ComparisonLine.Extends
#print axioms ANNS.ChapterIV.JetTopology.ComparisonLine.extension_exists
#print axioms ANNS.ChapterIV.JetTopology.ComparisonLine.unique_sheaf
#print axioms ANNS.ChapterIV.JetTopology.ComparisonLine.ueda_sheaf
#print axioms ANNS.ChapterIV.JetTopology.ComparisonLine.moduleOf
#print axioms ANNS.ChapterIV.JetTopology.ComparisonLine.immersion
#print axioms ANNS.ChapterIV.JetTopology.ComparisonLine.immersion_base
#print axioms ANNS.ChapterIV.JetTopology.ComparisonLine.normal_identification
#print axioms ANNS.ChapterIV.JetTopology.ComparisonLine.normal_unitary
#print axioms ANNS.ChapterIV.JetTopology.ComparisonLine.normal_extension
#print axioms ANNS.ChapterIV.JetTopology.ComparisonLine.normalOf
#print axioms ANNS.ChapterIV.JetTopology.ComparisonLine.divisorModule
#print axioms ANNS.ChapterIV.JetTopology.ComparisonLine.divisor_normal
#print axioms ANNS.ChapterIV.JetTopology.ComparisonLine.reduced_hypersurface
#print axioms ANNS.ChapterIV.JetTopology.ComparisonLine.normalPart
#print axioms ANNS.ChapterIV.JetTopology.ComparisonLine.assemble
#print axioms ANNS.ChapterIV.JetTopology.ComparisonLine.trace_assemble
#print axioms ANNS.ChapterIV.JetTopology.ComparisonLine.decomposition
#print axioms ANNS.ChapterIV.JetTopology.ComparisonLine.decomposition_fst
#print axioms ANNS.ChapterIV.JetTopology.ComparisonLine.comparison_eq
#print axioms ANNS.ChapterIV.JetTopology.ComparisonLine.flat_near
#print axioms ANNS.ChapterIV.JetTopology.ComparisonLine.trivial_on_neighborhood
#print axioms ANNS.ChapterIV.JetTopology.ComparisonLine.ueda_trivial_iff
#print axioms ANNS.ChapterIV.JetTopology.LinearTube.PowerGerm.factorial_terms
#print axioms ANNS.ChapterIV.JetTopology.LinearTube.PowerGerm.summable_factorial_iff
