import ANNSUedaBridge.AdicPlaneCompletion

open Set TopologicalSpace CategoryTheory Opposite
open ANNS.ChapterII Ringed ANNS.ChapterIII ComplexGeometry AnalyticGeometry
open ANNS.ChapterIV.JetTopology
open FormalPrinciple.Change FormalPrinciple.Change.Tower
open scoped Classical
noncomputable section


section General
variable {A S : Type} [CommRing A] [CommRing S] (d : SplitParameter A S)
example (a : A) : d.completion (Tower.of d.ideal a) = d.expansionMap a := d.preserves a
example (n : ℕ) : Nonempty (Jet d.ideal n ≃+* Jet (SplitParameter.axis S) n) :=
  ⟨d.dense.jetEquiv n⟩

variable {M : LocRingSpC} (D : DefiningIdeal M) {C : Set M.space} (p : C)
example (x : LocalRing M p.val) :
    (Model.value D p).hom (Model.entry D p x) = Tower.of (D.atPoint p.val) x :=
  Model.value_entry D p x
example (n : ℕ) :
    Function.Surjective ((level (D.atPoint p.val) n).comp (Model.value D p).hom) :=
  Model.finite_surjective D p n
end General

section Plane
open Cylinder.Plane
example : IsComplexSpace R := complex
example : J.IsCoherent := coherent
example (p : E) : p ∈ J.support ↔ p.2 = 0 := support p
example : ℂ ≃ₜ Y := identify
example (p : E) : LocalRing R p ≃+* Oka.HolGerm (ℂ × ℂ) := chart p
example (z : ℂ) : Jets z ≃+* PowerSeries (ANNS.HolomorphicGerm.O 0) := expand z
example (A : Opens ℂ) : PowerSeries (CommonDomain.Hol A) ≃+* Sec A := modelEquiv A
example {A B : Opens ℂ} (e : B ≤ A) (t : Series A) :
    res e (modelEquiv A t) = modelEquiv B (PowerSeries.map (CommonDomain.restrict e) t) :=
  natural e t
example : CommonDomain.sheaf ≅ directImage := sheafIso
example (a : CommonDomain.formal.stalk (0:ℂ)) :
    expand 0 (canonical 0 (germs 0 a)) = CommonDomain.compare 0 a := compare_value a
example : Function.Injective (canonical 0) := remark_2_20.1
example : ¬ Function.Surjective (canonical 0) := remark_2_20.2
example : (expand 0).symm CommonDomain.poles ∉ (canonical 0).range := not_represented
example (n : ℕ) : ∃ a : LocalRing R (point 0),
    level localIdeal n (canonical 0 (analytic a)) = level localIdeal n missing :=
  strict_comparison.1 n
example (n : ℕ) : Jet localIdeal n ≃+* Jet extendedIdeal n := entryFinite n
example (a : Stalk 0) :
    completeStalk (Tower.of extendedIdeal a) = canonical 0 a := completed_value a
example : ¬ IsPrecomplete extendedIdeal (Stalk 0) := not_precomplete
end Plane

#print axioms ANNS.ChapterIV.JetTopology.SplitParameter
#print axioms ANNS.ChapterIV.JetTopology.SplitParameter.expansion
#print axioms ANNS.ChapterIV.JetTopology.SplitParameter.div_lift
#print axioms ANNS.ChapterIV.JetTopology.SplitParameter.div_w
#print axioms ANNS.ChapterIV.JetTopology.SplitParameter.div_add
#print axioms ANNS.ChapterIV.JetTopology.SplitParameter.div_smul
#print axioms ANNS.ChapterIV.JetTopology.SplitParameter.div_mul
#print axioms ANNS.ChapterIV.JetTopology.SplitParameter.encode
#print axioms ANNS.ChapterIV.JetTopology.SplitParameter.coefficients
#print axioms ANNS.ChapterIV.JetTopology.SplitParameter.start
#print axioms ANNS.ChapterIV.JetTopology.SplitParameter.next_coeff
#print axioms ANNS.ChapterIV.JetTopology.SplitParameter.step
#print axioms ANNS.ChapterIV.JetTopology.SplitParameter.encode_add
#print axioms ANNS.ChapterIV.JetTopology.SplitParameter.encode_smul
#print axioms ANNS.ChapterIV.JetTopology.SplitParameter.encode_zero
#print axioms ANNS.ChapterIV.JetTopology.SplitParameter.encode_lift
#print axioms ANNS.ChapterIV.JetTopology.SplitParameter.prod_step
#print axioms ANNS.ChapterIV.JetTopology.SplitParameter.encode_mul
#print axioms ANNS.ChapterIV.JetTopology.SplitParameter.expansionMap
#print axioms ANNS.ChapterIV.JetTopology.SplitParameter.map_lift
#print axioms ANNS.ChapterIV.JetTopology.SplitParameter.map_times
#print axioms ANNS.ChapterIV.JetTopology.SplitParameter.map_parameter
#print axioms ANNS.ChapterIV.JetTopology.SplitParameter.constant
#print axioms ANNS.ChapterIV.JetTopology.SplitParameter.divide
#print axioms ANNS.ChapterIV.JetTopology.SplitParameter.reflect
#print axioms ANNS.ChapterIV.JetTopology.SplitParameter.ideal
#print axioms ANNS.ChapterIV.JetTopology.SplitParameter.axis
#print axioms ANNS.ChapterIV.JetTopology.SplitParameter.orders
#print axioms ANNS.ChapterIV.JetTopology.SplitParameter.polynomial_part
#print axioms ANNS.ChapterIV.JetTopology.SplitParameter.dense
#print axioms ANNS.ChapterIV.JetTopology.SplitParameter.completion
#print axioms ANNS.ChapterIV.JetTopology.SplitParameter.preserves
#print axioms ANNS.ChapterIV.JetTopology.SplitParameter.level_formula
#print axioms ANNS.ChapterIV.JetTopology.Cylinder.Ring
#print axioms ANNS.ChapterIV.JetTopology.Cylinder.embedding
#print axioms ANNS.ChapterIV.JetTopology.Cylinder.emb_regular
#print axioms ANNS.ChapterIV.JetTopology.Cylinder.base
#print axioms ANNS.ChapterIV.JetTopology.Cylinder.lift
#print axioms ANNS.ChapterIV.JetTopology.Cylinder.w
#print axioms ANNS.ChapterIV.JetTopology.Cylinder.induced
#print axioms ANNS.ChapterIV.JetTopology.Cylinder.split
#print axioms ANNS.ChapterIV.JetTopology.Cylinder.zero_base
#print axioms ANNS.ChapterIV.JetTopology.Cylinder.parameter_ne
#print axioms ANNS.ChapterIV.JetTopology.Cylinder.cylinder_exists
#print axioms ANNS.ChapterIV.JetTopology.Cylinder.at_zero
#print axioms ANNS.ChapterIV.JetTopology.Cylinder.divide
#print axioms ANNS.ChapterIV.JetTopology.Cylinder.identity
#print axioms ANNS.ChapterIV.JetTopology.Cylinder.splitAxis
#print axioms ANNS.ChapterIV.JetTopology.Cylinder.divide_of
#print axioms ANNS.ChapterIV.JetTopology.Cylinder.completion
#print axioms ANNS.ChapterIV.JetTopology.Cylinder.preserves
#print axioms ANNS.ChapterIV.JetTopology.Cylinder.coordinate
#print axioms ANNS.ChapterIV.JetTopology.Cylinder.iterate_regular
#print axioms ANNS.ChapterIV.JetTopology.Cylinder.divided
#print axioms ANNS.ChapterIV.JetTopology.Cylinder.coefficient
#print axioms ANNS.ChapterIV.JetTopology.Cylinder.regular
#print axioms ANNS.ChapterIV.JetTopology.Cylinder.formula
#print axioms ANNS.ChapterIV.JetTopology.Cylinder.common
#print axioms ANNS.ChapterIV.JetTopology.Cylinder.Plane.Ambient
#print axioms ANNS.ChapterIV.JetTopology.Cylinder.Plane.expansion
#print axioms ANNS.ChapterIV.JetTopology.Cylinder.Plane.range
#print axioms ANNS.ChapterIV.JetTopology.Cylinder.Plane.analyticMap
#print axioms ANNS.ChapterIV.JetTopology.Cylinder.Plane.commutes
#print axioms ANNS.ChapterIV.JetTopology.Cylinder.proper
#print axioms ANNS.ChapterIV.JetTopology.Cylinder.separated
#print axioms ANNS.ChapterIV.JetTopology.Cylinder.injective
#print axioms ANNS.ChapterIV.JetTopology.Cylinder.Plane.I
#print axioms ANNS.ChapterIV.JetTopology.Cylinder.Plane.D
#print axioms ANNS.ChapterIV.JetTopology.Cylinder.Plane.analytic_injective
#print axioms ANNS.ChapterIV.JetTopology.Cylinder.Plane.analytic_w
#print axioms ANNS.ChapterIV.JetTopology.Cylinder.Plane.extended
#print axioms ANNS.ChapterIV.JetTopology.Cylinder.Plane.dense
#print axioms ANNS.ChapterIV.JetTopology.Cylinder.Plane.finite
#print axioms ANNS.ChapterIV.JetTopology.Cylinder.Plane.completed
#print axioms ANNS.ChapterIV.JetTopology.Cylinder.Plane.completed_of
#print axioms ANNS.ChapterIV.JetTopology.Cylinder.Plane.ambient
#print axioms ANNS.ChapterIV.JetTopology.Cylinder.Plane.compatible
#print axioms ANNS.ChapterIV.JetTopology.Cylinder.Plane.E
#print axioms ANNS.ChapterIV.JetTopology.Cylinder.Plane.xy
#print axioms ANNS.ChapterIV.JetTopology.Cylinder.Plane.atlas
#print axioms ANNS.ChapterIV.JetTopology.Cylinder.Plane.R
#print axioms ANNS.ChapterIV.JetTopology.Cylinder.Plane.good
#print axioms ANNS.ChapterIV.JetTopology.Cylinder.Plane.complex
#print axioms ANNS.ChapterIV.JetTopology.Cylinder.Plane.globalW
#print axioms ANNS.ChapterIV.JetTopology.Cylinder.Plane.J
#print axioms ANNS.ChapterIV.JetTopology.Cylinder.Plane.coherent
#print axioms ANNS.ChapterIV.JetTopology.Cylinder.Plane.support
#print axioms ANNS.ChapterIV.JetTopology.Cylinder.Plane.translate
#print axioms ANNS.ChapterIV.JetTopology.Cylinder.Plane.regular
#print axioms ANNS.ChapterIV.JetTopology.Cylinder.Plane.section_value
#print axioms ANNS.ChapterIV.JetTopology.Cylinder.Plane.read
#print axioms ANNS.ChapterIV.JetTopology.Cylinder.Plane.atPoint
#print axioms ANNS.ChapterIV.JetTopology.Cylinder.Plane.at_germ
#print axioms ANNS.ChapterIV.JetTopology.Cylinder.Plane.sectionOf
#print axioms ANNS.ChapterIV.JetTopology.Cylinder.Plane.of_regular
#print axioms ANNS.ChapterIV.JetTopology.Cylinder.Plane.onto
#print axioms ANNS.ChapterIV.JetTopology.Cylinder.Plane.one_to_one
#print axioms ANNS.ChapterIV.JetTopology.Cylinder.Plane.chart
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.Tower.DenseMap.comp
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.Tower.DenseMap.of_equiv
#print axioms ANNS.ChapterIV.JetTopology.Cylinder.Plane.point
#print axioms ANNS.ChapterIV.JetTopology.Cylinder.Plane.chart_germ
#print axioms ANNS.ChapterIV.JetTopology.Cylinder.Plane.chart_w
#print axioms ANNS.ChapterIV.JetTopology.Cylinder.Plane.axis_ideal
#print axioms ANNS.ChapterIV.JetTopology.Cylinder.Plane.seriesMap
#print axioms ANNS.ChapterIV.JetTopology.Cylinder.Plane.comparison
#print axioms ANNS.ChapterIV.JetTopology.Cylinder.Plane.expand
#print axioms ANNS.ChapterIV.JetTopology.Cylinder.Plane.expand_of
#print axioms ANNS.ChapterIV.JetTopology.Cylinder.Plane.Jets
#print axioms ANNS.ChapterIV.JetTopology.Cylinder.Plane.finite_iff
#print axioms ANNS.ChapterIV.JetTopology.Cylinder.Plane.expand_analytic
#print axioms ANNS.ChapterIV.JetTopology.Cylinder.Plane.expand_section
#print axioms ANNS.ChapterIV.JetTopology.Cylinder.Plane.shifted
#print axioms ANNS.ChapterIV.JetTopology.Cylinder.Plane.shifted_at
#print axioms ANNS.ChapterIV.JetTopology.Cylinder.Plane.shift_slope
#print axioms ANNS.ChapterIV.JetTopology.Cylinder.Plane.shift_iterate
#print axioms ANNS.ChapterIV.JetTopology.Cylinder.Plane.shift_coeff
#print axioms ANNS.ChapterIV.JetTopology.Cylinder.Plane.coeff_regular
#print axioms ANNS.ChapterIV.JetTopology.Cylinder.Plane.coeff_at
#print axioms ANNS.ChapterIV.JetTopology.Cylinder.Plane.Y
#print axioms ANNS.ChapterIV.JetTopology.Cylinder.Plane.axis
#print axioms ANNS.ChapterIV.JetTopology.Cylinder.Plane.vertical
#print axioms ANNS.ChapterIV.JetTopology.Cylinder.Plane.retract
#print axioms ANNS.ChapterIV.JetTopology.Cylinder.Plane.identify
#print axioms ANNS.ChapterIV.JetTopology.Cylinder.Plane.traceOpen
#print axioms ANNS.ChapterIV.JetTopology.Cylinder.Plane.traceOpen_mono
#print axioms ANNS.ChapterIV.JetTopology.Cylinder.Plane.Sec
#print axioms ANNS.ChapterIV.JetTopology.Cylinder.Plane.inc
#print axioms ANNS.ChapterIV.JetTopology.Cylinder.Plane.atJet
#print axioms ANNS.ChapterIV.JetTopology.Cylinder.Plane.sec_ext
#print axioms ANNS.ChapterIV.JetTopology.Cylinder.Plane.readings
#print axioms ANNS.ChapterIV.JetTopology.Cylinder.Plane.local_read
#print axioms ANNS.ChapterIV.JetTopology.Cylinder.Plane.readFn
#print axioms ANNS.ChapterIV.JetTopology.Cylinder.Plane.read_local
#print axioms ANNS.ChapterIV.JetTopology.Cylinder.Plane.readHol
#print axioms ANNS.ChapterIV.JetTopology.Cylinder.Plane.extract
#print axioms ANNS.ChapterIV.JetTopology.Cylinder.Plane.extract_coeff
#print axioms ANNS.ChapterIV.JetTopology.Cylinder.Plane.translate_base
#print axioms ANNS.ChapterIV.JetTopology.Cylinder.Plane.base_value
#print axioms ANNS.ChapterIV.JetTopology.Cylinder.Plane.atBase
#print axioms ANNS.ChapterIV.JetTopology.Cylinder.Plane.base_apply
#print axioms ANNS.ChapterIV.JetTopology.Cylinder.Plane.at_read
#print axioms ANNS.ChapterIV.JetTopology.Cylinder.Plane.at_series
#print axioms ANNS.ChapterIV.JetTopology.Cylinder.Plane.tube
#print axioms ANNS.ChapterIV.JetTopology.Cylinder.Plane.horizontal
#print axioms ANNS.ChapterIV.JetTopology.Cylinder.Plane.normal
#print axioms ANNS.ChapterIV.JetTopology.Cylinder.Plane.evalAxis
#print axioms ANNS.ChapterIV.JetTopology.Cylinder.Plane.horizontal_germ
#print axioms ANNS.ChapterIV.JetTopology.Cylinder.Plane.normal_germ
#print axioms ANNS.ChapterIV.JetTopology.Cylinder.Plane.Series
#print axioms ANNS.ChapterIV.JetTopology.Cylinder.Plane.truncation
#print axioms ANNS.ChapterIV.JetTopology.Cylinder.Plane.truncation_expansion
#print axioms ANNS.ChapterIV.JetTopology.Cylinder.Plane.truncation_coeff
#print axioms ANNS.ChapterIV.JetTopology.Cylinder.Plane.pointJet
#print axioms ANNS.ChapterIV.JetTopology.Cylinder.Plane.expand_pointJet
#print axioms ANNS.ChapterIV.JetTopology.Cylinder.Plane.jet_level
#print axioms ANNS.ChapterIV.JetTopology.Cylinder.Plane.project
#print axioms ANNS.ChapterIV.JetTopology.Cylinder.Plane.inc_project
#print axioms ANNS.ChapterIV.JetTopology.Cylinder.Plane.assemble
#print axioms ANNS.ChapterIV.JetTopology.Cylinder.Plane.at_inc
#print axioms ANNS.ChapterIV.JetTopology.Cylinder.Plane.representable
#print axioms ANNS.ChapterIV.JetTopology.Cylinder.Plane.assembled_regular
#print axioms ANNS.ChapterIV.JetTopology.Cylinder.Plane.realize
#print axioms ANNS.ChapterIV.JetTopology.Cylinder.Plane.realize_jet
#print axioms ANNS.ChapterIV.JetTopology.Cylinder.Plane.realize_extract
#print axioms ANNS.ChapterIV.JetTopology.Cylinder.Plane.extract_realize
#print axioms ANNS.ChapterIV.JetTopology.Cylinder.Plane.modelEquiv
#print axioms ANNS.ChapterIV.JetTopology.Cylinder.Plane.symm_extract
#print axioms ANNS.ChapterIV.JetTopology.Cylinder.Plane.res
#print axioms ANNS.ChapterIV.JetTopology.Cylinder.Plane.restrict_extract
#print axioms ANNS.ChapterIV.JetTopology.Cylinder.Plane.natural
#print axioms ANNS.ChapterIV.JetTopology.Cylinder.Plane.projection
#print axioms ANNS.ChapterIV.JetTopology.Cylinder.Plane.underlying
#print axioms ANNS.ChapterIV.JetTopology.Cylinder.Plane.pushed
#print axioms ANNS.ChapterIV.JetTopology.Cylinder.Plane.directImage
#print axioms ANNS.ChapterIV.JetTopology.Cylinder.Plane.presheafIso
#print axioms ANNS.ChapterIV.JetTopology.Cylinder.Plane.sheafIso
#print axioms ANNS.ChapterIV.JetTopology.Cylinder.Plane.stalkIso
#print axioms ANNS.ChapterIV.JetTopology.Cylinder.Plane.transport_germ
#print axioms ANNS.ChapterIV.JetTopology.Cylinder.Plane.centered
#print axioms ANNS.ChapterIV.JetTopology.Cylinder.Plane.centered_series
#print axioms ANNS.ChapterIV.JetTopology.Cylinder.Plane.Stalk
#print axioms ANNS.ChapterIV.JetTopology.Cylinder.Plane.canonical
#print axioms ANNS.ChapterIV.JetTopology.Cylinder.Plane.square
#print axioms ANNS.ChapterIV.JetTopology.Cylinder.Plane.germs
#print axioms ANNS.ChapterIV.JetTopology.Cylinder.Plane.compare_value
#print axioms ANNS.ChapterIV.JetTopology.Cylinder.Plane.inverse_square
#print axioms ANNS.ChapterIV.JetTopology.Cylinder.Plane.canonical_injective
#print axioms ANNS.ChapterIV.JetTopology.Cylinder.Plane.missing
#print axioms ANNS.ChapterIV.JetTopology.Cylinder.Plane.not_represented
#print axioms ANNS.ChapterIV.JetTopology.Cylinder.Plane.remark_2_20
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.Model.onCenter
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.Model.restrictAnalytic
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.Model.onCenterMap
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.Model.restrictAnalytic_map
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.Model.entryEval
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.Model.entry
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.Model.entry_germ
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.Model.value_entry
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.Model.finite_surjective
#print axioms ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.Model.injective_of_separated
#print axioms ANNS.ChapterIV.JetTopology.Cylinder.Plane.localIdeal
#print axioms ANNS.ChapterIV.JetTopology.Cylinder.Plane.analytic
#print axioms ANNS.ChapterIV.JetTopology.Cylinder.Plane.extendedIdeal
#print axioms ANNS.ChapterIV.JetTopology.Cylinder.Plane.canonical_analytic
#print axioms ANNS.ChapterIV.JetTopology.Cylinder.Plane.via_germs
#print axioms ANNS.ChapterIV.JetTopology.Cylinder.Plane.factor
#print axioms ANNS.ChapterIV.JetTopology.Cylinder.Plane.analytic_mono
#print axioms ANNS.ChapterIV.JetTopology.Cylinder.Plane.analytic_ideal
#print axioms ANNS.ChapterIV.JetTopology.Cylinder.Plane.analytic_dense
#print axioms ANNS.ChapterIV.JetTopology.Cylinder.Plane.entryFinite
#print axioms ANNS.ChapterIV.JetTopology.Cylinder.Plane.completeStalk
#print axioms ANNS.ChapterIV.JetTopology.Cylinder.Plane.orders
#print axioms ANNS.ChapterIV.JetTopology.Cylinder.Plane.finite_agrees
#print axioms ANNS.ChapterIV.JetTopology.Cylinder.Plane.completed_value
#print axioms ANNS.ChapterIV.JetTopology.Cylinder.Plane.separated_stalk
#print axioms ANNS.ChapterIV.JetTopology.Cylinder.Plane.not_precomplete
#print axioms ANNS.ChapterIV.JetTopology.Cylinder.Plane.strict_comparison
