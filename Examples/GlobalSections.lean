import ANNSUedaBridge.GlobalInfiniteOrder
open Set Function Topology
open ANNS.ChapterIV.JetTopology
noncomputable section
set_option maxHeartbeats 750000
set_option synthInstance.maxHeartbeats 160000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
open ANNS.ChapterIII ANNS.ChapterIII.FiberExpansion ANNS.ChapterIII.FiberExpansion.Line
open ANNS.ChapterIV.JetTopology.LinearTube

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6400
open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed
open Descent Descent.Frame OrderedCech OrderedCech.Comparison
open Set Function
open scoped Topology
attribute [local instance] OrderedCech.has_ext
open ComplexGeometry ComplexGeometry.AnalyticGeometry
open Potentials.FlatLines
open ANNS.ChapterIII.UedaEstimate.Cech
open Filter ComplexTangent HolBundle
open UedaEstimate UedaEstimate.Cech UedaEstimate.Bundle Laurent
open scoped Bundle
variable {X : TopCat.{0}} {B : ComplexGeometry.Atlas X} {V : X → Type}
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
  [TopologicalSpace (_root_.Bundle.TotalSpace (H 1) V)]
variable (P : HolBundle.Presentation B V 1)
variable {A D : Opens ℂ} {x : X} {w : ℂ}

open Ueda Ueda.Geometry Ueda.Formal
open ANNS.ChapterIV.SmoothCurve ANNS.ChapterIV.GermCohomology
open scoped Manifold ContDiff DirectSum ANNS.ChapterIV.SmoothCurve.Line.GlobalJet
open ComplexGeometry.Atlas
open ANNS.NonnegativeCohomology ANNS.ChapterIII.Bumping
open scoped ANNS.ChapterIII.SectionTopology ANNS.ChapterIII.SectionTopology.Cech
attribute [local instance] Scalar.models
open Kazama
attribute [local instance] oneScalars

open FunctionsZero
open GlobalSections
open LinearModel (charted manifold compatible dilation)
variable [T2Space X] [SecondCountableTopology X] [CompactSpace X]
  (b : B.Pure 1) (h : P.IsUnitaryFlat)
  (u : P.I → Torus) {a : Edges P.U Torus} (p : Represents P a)

example (i n : ℕ) (f : Line.Sections P (stageDisc i)) :
    let _ := charted P b
    let _ := manifold P b
    let _ := projective (center V)
    proposition_3_2 P b h u p
      (GlobalSections.series (center V) (trace P (compatible P b) i f)) n =
      sectionTerm P u p h i n f :=
  completed_germ P b h u p i f n

include h in
example :
    let _ := charted P b
    let _ := manifold P b
    Injective (GlobalSections.series (center V)) :=
  (proposition_3_3 P b h).2.2.1

example (x : ⨁ k, Global P u p k) (n : ℕ) :
    let _ := charted P b
    let _ := manifold P b
    let _ := projective (center V)
    proposition_3_2 P b h u p
        (GlobalSections.series (center V) (polynomial P u p h (compatible P b) x)) n = x n :=
  completed_polynomial P b h u p x n

include h in
example :
    let _ := charted P b
    let _ := manifold P b
    FiniteDimensional ℂ (Along (center V)) ↔
      ∀ᶠ n in atTop,Subsingleton (Global P u p n) :=
  proposition_3_7_criterion P b h u p

variable [ConnectedSpace X]

example (n : ℕ) :
    Module.finrank ℂ (Global P u p n) =
      if addOrderOf (line P) ∣ n then 1 else 0 :=
  coefficient_dimension P u p n

include h in
example :
    let _ := charted P b
    let _ := manifold P b
    FiniteDimensional ℂ (Along (center V)) ↔ ¬ IsOfFinAddOrder (line P) :=
  finite_iff_nontorsion P b h

example (hn : ¬ IsOfFinAddOrder (line P)) (c : ℂ) :
    let _ := charted P b
    let _ := manifold P b
    let _ := GlobalSections.natural (center V)
    constantsIso P b h hn c = GlobalSections.constants (center V) c :=
  constantsIso_apply P b h hn c

end
#print axioms ANNS.ChapterIV.JetTopology.GlobalSections.scalars
#print axioms ANNS.ChapterIV.JetTopology.GlobalSections.Along
#print axioms ANNS.ChapterIV.JetTopology.GlobalSections.Completion
#print axioms ANNS.ChapterIV.JetTopology.GlobalSections.Thick
#print axioms ANNS.ChapterIV.JetTopology.GlobalSections.atPoint
#print axioms ANNS.ChapterIV.JetTopology.GlobalSections.ext
#print axioms ANNS.ChapterIV.JetTopology.GlobalSections.atPoint_smul
#print axioms ANNS.ChapterIV.JetTopology.GlobalSections.glue
#print axioms ANNS.ChapterIV.JetTopology.GlobalSections.ofOpen
#print axioms ANNS.ChapterIV.JetTopology.GlobalSections.local_section
#print axioms ANNS.ChapterIV.JetTopology.GlobalSections.realize
#print axioms ANNS.ChapterIV.JetTopology.GlobalSections.restrictJet
#print axioms ANNS.ChapterIV.JetTopology.GlobalSections.restrictJet_ev
#print axioms ANNS.ChapterIV.JetTopology.GlobalSections.down_restrictJet
#print axioms ANNS.ChapterIV.JetTopology.GlobalSections.lift
#print axioms ANNS.ChapterIV.JetTopology.GlobalSections.restrict_lift
#print axioms ANNS.ChapterIV.JetTopology.GlobalSections.restrict_surjective
#print axioms ANNS.ChapterIV.JetTopology.GlobalSections.level
#print axioms ANNS.ChapterIV.JetTopology.GlobalSections.level_down
#print axioms ANNS.ChapterIV.JetTopology.GlobalSections.level_ext
#print axioms ANNS.ChapterIV.JetTopology.GlobalSections.level_onto
#print axioms ANNS.ChapterIV.JetTopology.GlobalSections.series
#print axioms ANNS.ChapterIV.JetTopology.GlobalSections.level_series
#print axioms ANNS.ChapterIV.JetTopology.GlobalSections.homogeneous
#print axioms ANNS.ChapterIV.JetTopology.GlobalSections.homogeneous_at
#print axioms ANNS.ChapterIV.JetTopology.GlobalSections.detection
#print axioms ANNS.ChapterIV.JetTopology.TwistSections.vectors
#print axioms ANNS.ChapterIV.JetTopology.TwistSections.sections
#print axioms ANNS.ChapterIV.JetTopology.TwistSections.coeffs
#print axioms ANNS.ChapterIV.JetTopology.TwistSections.coeffs_at
#print axioms ANNS.ChapterIV.JetTopology.TwistSections.hol
#print axioms ANNS.ChapterIV.JetTopology.TwistSections.glue_value
#print axioms ANNS.ChapterIV.JetTopology.TwistSections.relation
#print axioms ANNS.ChapterIV.JetTopology.TwistSections.make
#print axioms ANNS.ChapterIV.JetTopology.TwistSections.make_coeffs
#print axioms ANNS.ChapterIV.JetTopology.TwistSections.coeffs_ext
#print axioms ANNS.ChapterIV.JetTopology.TwistSections.coeffs_add
#print axioms ANNS.ChapterIV.JetTopology.TwistSections.coeffs_smul
#print axioms ANNS.ChapterIV.JetTopology.LinearTube.FunctionsZero.Global
#print axioms ANNS.ChapterIV.JetTopology.LinearTube.FunctionsZero.trans
#print axioms ANNS.ChapterIV.JetTopology.LinearTube.FunctionsZero.value
#print axioms ANNS.ChapterIV.JetTopology.LinearTube.FunctionsZero.finite
#print axioms ANNS.ChapterIV.JetTopology.LinearTube.FunctionsZero.value_hol
#print axioms ANNS.ChapterIV.JetTopology.LinearTube.FunctionsZero.value_law
#print axioms ANNS.ChapterIV.JetTopology.LinearTube.FunctionsZero.value_ext
#print axioms ANNS.ChapterIV.JetTopology.LinearTube.FunctionsZero.value_add
#print axioms ANNS.ChapterIV.JetTopology.LinearTube.FunctionsZero.value_smul
#print axioms ANNS.ChapterIV.JetTopology.LinearTube.FunctionsZero.value_zero
#print axioms ANNS.ChapterIV.JetTopology.LinearTube.FunctionsZero.term
#print axioms ANNS.ChapterIV.JetTopology.LinearTube.FunctionsZero.term_apply
#print axioms ANNS.ChapterIV.JetTopology.LinearTube.FunctionsZero.monomial
#print axioms ANNS.ChapterIV.JetTopology.LinearTube.FunctionsZero.monomial_at
#print axioms ANNS.ChapterIV.JetTopology.LinearTube.FunctionsZero.monomial_insert
#print axioms ANNS.ChapterIV.JetTopology.LinearTube.FunctionsZero.monomial_good
#print axioms ANNS.ChapterIV.JetTopology.LinearTube.FunctionsZero.includeTerm
#print axioms ANNS.ChapterIV.JetTopology.LinearTube.FunctionsZero.include_at
#print axioms ANNS.ChapterIV.JetTopology.LinearTube.FunctionsZero.zero_mem_center
#print axioms ANNS.ChapterIV.JetTopology.LinearTube.FunctionsZero.include_injective
#print axioms ANNS.ChapterIV.JetTopology.LinearTube.FunctionsZero.trace
#print axioms ANNS.ChapterIV.JetTopology.LinearTube.FunctionsZero.represent
#print axioms ANNS.ChapterIV.JetTopology.LinearTube.FunctionsZero.sectionTerm
#print axioms ANNS.ChapterIV.JetTopology.LinearTube.FunctionsZero.weight_section
#print axioms ANNS.ChapterIV.JetTopology.LinearTube.FunctionsZero.extract
#print axioms ANNS.ChapterIV.JetTopology.LinearTube.FunctionsZero.mono_weight
#print axioms ANNS.ChapterIV.JetTopology.LinearTube.FunctionsZero.on_weight
#print axioms ANNS.ChapterIV.JetTopology.LinearTube.FunctionsZero.off_weight
#print axioms ANNS.ChapterIV.JetTopology.LinearTube.FunctionsZero.term_zero
#print axioms ANNS.ChapterIV.JetTopology.LinearTube.FunctionsZero.faithful
#print axioms ANNS.ChapterIV.JetTopology.LinearTube.FunctionsZero.polynomial
#print axioms ANNS.ChapterIV.JetTopology.LinearTube.FunctionsZero.polynomial_single
#print axioms ANNS.ChapterIV.JetTopology.LinearTube.FunctionsZero.polynomial_weight
#print axioms ANNS.ChapterIV.JetTopology.LinearTube.FunctionsZero.polynomial_injective
#print axioms ANNS.ChapterIV.JetTopology.LinearTube.FunctionsZero.finite_tail
#print axioms ANNS.ChapterIV.JetTopology.LinearTube.FunctionsZero.weight_lift
#print axioms ANNS.ChapterIV.JetTopology.LinearTube.FunctionsZero.Partial
#print axioms ANNS.ChapterIV.JetTopology.LinearTube.FunctionsZero.part_finite
#print axioms ANNS.ChapterIV.JetTopology.LinearTube.FunctionsZero.partial_separated
#print axioms ANNS.ChapterIV.JetTopology.LinearTube.FunctionsZero.assemble
#print axioms ANNS.ChapterIV.JetTopology.LinearTube.FunctionsZero.read_partial
#print axioms ANNS.ChapterIV.JetTopology.LinearTube.FunctionsZero.parts
#print axioms ANNS.ChapterIV.JetTopology.LinearTube.FunctionsZero.parts_apply
#print axioms ANNS.ChapterIV.JetTopology.LinearTube.FunctionsZero.parts_eq
#print axioms ANNS.ChapterIV.JetTopology.LinearTube.FunctionsZero.readJet
#print axioms ANNS.ChapterIV.JetTopology.LinearTube.FunctionsZero.readJet_weight
#print axioms ANNS.ChapterIV.JetTopology.LinearTube.FunctionsZero.readJet_trace
#print axioms ANNS.ChapterIV.JetTopology.LinearTube.FunctionsZero.readJet_polynomial
#print axioms ANNS.ChapterIV.JetTopology.LinearTube.FunctionsZero.readJet_assemble
#print axioms ANNS.ChapterIV.JetTopology.LinearTube.FunctionsZero.discard
#print axioms ANNS.ChapterIV.JetTopology.LinearTube.FunctionsZero.components
#print axioms ANNS.ChapterIV.JetTopology.LinearTube.FunctionsZero.coordinate_eq
#print axioms ANNS.ChapterIV.JetTopology.LinearTube.FunctionsZero.components_bijective
#print axioms ANNS.ChapterIV.JetTopology.GlobalSections.jetSpace
#print axioms ANNS.ChapterIV.JetTopology.GlobalSections.tower
#print axioms ANNS.ChapterIV.JetTopology.GlobalSections.projective
#print axioms ANNS.ChapterIV.JetTopology.GlobalSections.projective_iff
#print axioms ANNS.ChapterIV.JetTopology.LinearTube.FunctionsZero.partsTVS
#print axioms ANNS.ChapterIV.JetTopology.LinearTube.FunctionsZero.productIso
#print axioms ANNS.ChapterIV.JetTopology.GlobalSections.Around
#print axioms ANNS.ChapterIV.JetTopology.GlobalSections.Source
#print axioms ANNS.ChapterIV.JetTopology.GlobalSections.leg
#print axioms ANNS.ChapterIV.JetTopology.GlobalSections.leg_restrict
#print axioms ANNS.ChapterIV.JetTopology.GlobalSections.leg_onto
#print axioms ANNS.ChapterIV.JetTopology.GlobalSections.test
#print axioms ANNS.ChapterIV.JetTopology.GlobalSections.natural
#print axioms ANNS.ChapterIV.JetTopology.GlobalSections.defines
#print axioms ANNS.ChapterIV.JetTopology.GlobalSections.group
#print axioms ANNS.ChapterIV.JetTopology.GlobalSections.convex
#print axioms ANNS.ChapterIV.JetTopology.GlobalSections.leg_continuous
#print axioms ANNS.ChapterIV.JetTopology.GlobalSections.natural_iff
#print axioms ANNS.ChapterIV.JetTopology.LinearTube.FunctionsZero.discAround
#print axioms ANNS.ChapterIV.JetTopology.LinearTube.FunctionsZero.asSection
#print axioms ANNS.ChapterIV.JetTopology.LinearTube.FunctionsZero.evaluate_asSection
#print axioms ANNS.ChapterIV.JetTopology.LinearTube.FunctionsZero.leg_disc
#print axioms ANNS.ChapterIV.JetTopology.LinearTube.FunctionsZero.disc_test
#print axioms ANNS.ChapterIV.JetTopology.LinearTube.FunctionsZero.testLoop
#print axioms ANNS.ChapterIV.JetTopology.LinearTube.FunctionsZero.value_continuous
#print axioms ANNS.ChapterIV.JetTopology.LinearTube.FunctionsZero.Point
#print axioms ANNS.ChapterIV.JetTopology.LinearTube.FunctionsZero.evalMap
#print axioms ANNS.ChapterIV.JetTopology.LinearTube.FunctionsZero.evalMap_injective
#print axioms ANNS.ChapterIV.JetTopology.LinearTube.FunctionsZero.eval_embedding
#print axioms ANNS.ChapterIV.JetTopology.LinearTube.FunctionsZero.coefficient
#print axioms ANNS.ChapterIV.JetTopology.LinearTube.FunctionsZero.coefficient_trace
#print axioms ANNS.ChapterIV.JetTopology.LinearTube.FunctionsZero.coefficient_continuous
#print axioms ANNS.ChapterIV.JetTopology.LinearTube.FunctionsZero.all_continuous
#print axioms ANNS.ChapterIV.JetTopology.LinearTube.FunctionsZero.separated
#print axioms ANNS.ChapterIV.JetTopology.LinearTube.FunctionsZero.kernel
#print axioms ANNS.ChapterIV.JetTopology.LinearTube.FunctionsZero.series_continuous
#print axioms ANNS.ChapterIV.JetTopology.LinearTube.FunctionsZero.readJet_continuous
#print axioms ANNS.ChapterIV.JetTopology.LinearTube.FunctionsZero.complete_test
#print axioms ANNS.ChapterIV.JetTopology.LinearTube.FunctionsZero.readJet_bijective
#print axioms ANNS.ChapterIV.JetTopology.LinearTube.FunctionsZero.stabilization
#print axioms ANNS.ChapterIV.JetTopology.LinearTube.FunctionsZero.criterion
#print axioms ANNS.ChapterIV.JetTopology.LinearTube.FunctionsZero.assemble_continuous
#print axioms ANNS.ChapterIV.JetTopology.LinearTube.FunctionsZero.stable
#print axioms ANNS.ChapterIV.JetTopology.LinearTube.FunctionsZero.stable_inverse
#print axioms ANNS.ChapterIV.JetTopology.LinearTube.FunctionsZero.finiteJet
#print axioms ANNS.ChapterIV.JetTopology.LinearTube.FunctionsZero.proposition_3_2
#print axioms ANNS.ChapterIV.JetTopology.LinearTube.FunctionsZero.completed_germ
#print axioms ANNS.ChapterIV.JetTopology.LinearTube.FunctionsZero.jet_coordinates
#print axioms ANNS.ChapterIV.JetTopology.LinearTube.FunctionsZero.proposition_3_3
#print axioms ANNS.ChapterIV.JetTopology.LinearTube.FunctionsZero.proposition_3_7_injective
#print axioms ANNS.ChapterIV.JetTopology.LinearTube.FunctionsZero.completed_polynomial
#print axioms ANNS.ChapterIV.JetTopology.LinearTube.FunctionsZero.proposition_3_7_criterion
#print axioms ANNS.ChapterIV.JetTopology.LinearTube.FunctionsZero.proposition_3_7
#print axioms ANNS.ChapterIV.JetTopology.LinearTube.FunctionsZero.coefficient_dimension
#print axioms ANNS.ChapterIV.JetTopology.LinearTube.FunctionsZero.coefficient_vanishes
#print axioms ANNS.ChapterIV.JetTopology.LinearTube.FunctionsZero.tail_iff
#print axioms ANNS.ChapterIV.JetTopology.LinearTube.FunctionsZero.finite_iff_nontorsion
#print axioms ANNS.ChapterIV.JetTopology.GlobalSections.constants
#print axioms ANNS.ChapterIV.JetTopology.GlobalSections.constant_at
#print axioms ANNS.ChapterIV.JetTopology.GlobalSections.constants_injective
#print axioms ANNS.ChapterIV.JetTopology.LinearTube.FunctionsZero.constants_onto
#print axioms ANNS.ChapterIV.JetTopology.LinearTube.FunctionsZero.constantsIso
#print axioms ANNS.ChapterIV.JetTopology.LinearTube.FunctionsZero.constantsIso_apply
