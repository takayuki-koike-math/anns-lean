import ANNSUedaBridge.TwistedTransitions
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
open Ueda Ueda.Geometry
open ANNS.ChapterIV.SmoothCurve
open scoped Manifold ContDiff
open ComplexGeometry.Atlas
variable (b : B.Pure 1)
open ANNS.ChapterIV.JetTopology.LinearTube.LinearModel

local notation "I₂" => 𝓘(ℂ,ℂ × ℂ)

open ANNS.ChapterIV.GermCohomology
open AnalyticGerm FormalCoefficient Logarithmic AnalyticPicard
open OrderedCech.TopologicalComparison
variable [T2Space X] [SecondCountableTopology X] [CompactSpace X] [Finite P.I]
  (h : P.IsUnitaryFlat) (l : PlaneCover P)


open scoped ANNS.ChapterIV.SmoothCurve.Logarithmic
open ANNS.ChapterIV.SmoothCurve.Line.InfinitesimalLayer

variable (u : P.I → Torus) {a : Edges P.U Torus} (p : Represents P a)

open Powers
variable {n m : ℕ}
open scoped DirectSum
open JetSystem

example :
    let _ := charted P b
    let _ := manifold P b
    Injective (polynomialAtCenter P b h l u p) :=
  proposition_3_7_injective P b h l u p

example (i : ℕ) (x : HOne P (stageDisc i)) (n : ℕ) :
    let _ := charted P b
    let _ := manifold P b
    let _ : T2Space (Total V) := (complex P).hausdorff
    let _ := projectiveUniform (reduced P b) (center_compact P)
    proposition_3_2 P b h l u p (formalMap P b h l (germ P i x)) n =
      Line.coeff P u h (radial i) p l x n :=
  completed_germ P b h l u p i x n

example (x : ⨁ n, Powers.Group P u p n) (i : ℕ) :
    let _ := charted P b
    let _ := manifold P b
    let _ : T2Space (Total V) := (complex P).hausdorff
    let _ := projectiveUniform (reduced P b) (center_compact P)
    proposition_3_2 P b h l u p (rhoHat (center V) (polynomialAtCenter P b h l u p x)) i =
      x i :=
  completed_polynomial P b h l u p x i

include b h l in
example [FiniteDimensional ℂ (Germ P)] :
    ∀ᶠ N in atTop, Bijective (readJet P b h l u p N) :=
  stabilization P b h l u p

open Best
variable [ConnectedSpace X] (g : Good P.U)
include h l g in
example :
    let _ := charted P b
    let _ := manifold P b
    FiniteDimensional ℂ (convergent (center V)).HOne ↔
      (∀ᶠ n in atTop, Subsingleton (Powers.Group P u p n)) ∧
        Exponential (Best.Flat.C B a) :=
  proposition_3_7_criterion P b h l u p g

end
#print axioms ANNS.ChapterIV.JetTopology.PolynomialLift.read
#print axioms ANNS.ChapterIV.JetTopology.PolynomialLift.hol
#print axioms ANNS.ChapterIV.JetTopology.PolynomialLift.write_read
#print axioms ANNS.ChapterIV.JetTopology.PolynomialLift.relation
#print axioms ANNS.ChapterIV.JetTopology.PolynomialLift.cycles
#print axioms ANNS.ChapterIV.JetTopology.PolynomialLift.compare
#print axioms ANNS.ChapterIV.JetTopology.PolynomialLift.project
#print axioms ANNS.ChapterIV.JetTopology.PolynomialLift.onto
#print axioms ANNS.ChapterIV.JetTopology.PolynomialLift.project_eq
#print axioms ANNS.ChapterIV.JetTopology.PolynomialLift.read_on
#print axioms ANNS.ChapterIV.JetTopology.PolynomialLift.read_add
#print axioms ANNS.ChapterIV.JetTopology.PolynomialLift.read_smul
#print axioms ANNS.ChapterIV.JetTopology.PolynomialLift.coherent
#print axioms ANNS.ChapterIV.JetTopology.PolynomialLift.models
#print axioms ANNS.ChapterIV.JetTopology.PolynomialLift.leray
#print axioms ANNS.ChapterIV.JetTopology.PolynomialLift.finite
#print axioms ANNS.ChapterIV.JetTopology.LinearTube.Powers.Group
#print axioms ANNS.ChapterIV.JetTopology.LinearTube.Powers.rank
#print axioms ANNS.ChapterIV.JetTopology.LinearTube.Powers.finite
#print axioms ANNS.ChapterIV.JetTopology.LinearTube.Powers.basis
#print axioms ANNS.ChapterIV.JetTopology.LinearTube.Powers.basis_presents
#print axioms ANNS.ChapterIV.JetTopology.LinearTube.Powers.leray
#print axioms ANNS.ChapterIV.JetTopology.LinearTube.Powers.rows
#print axioms ANNS.ChapterIV.JetTopology.LinearTube.Powers.projection
#print axioms ANNS.ChapterIV.JetTopology.LinearTube.Powers.onto
#print axioms ANNS.ChapterIV.JetTopology.LinearTube.Powers.proj_eq
#print axioms ANNS.ChapterIV.JetTopology.LinearTube.Powers.entries
#print axioms ANNS.ChapterIV.JetTopology.LinearTube.Powers.poly
#print axioms ANNS.ChapterIV.JetTopology.LinearTube.Powers.cycle
#print axioms ANNS.ChapterIV.JetTopology.LinearTube.Powers.evaluate
#print axioms ANNS.ChapterIV.JetTopology.LinearTube.Powers.lifted
#print axioms ANNS.ChapterIV.JetTopology.LinearTube.Powers.polynomial
#print axioms ANNS.ChapterIV.JetTopology.LinearTube.Powers.onDisc
#print axioms ANNS.ChapterIV.JetTopology.LinearTube.Powers.onDisc_apply
#print axioms ANNS.ChapterIV.JetTopology.LinearTube.Powers.expand_other
#print axioms ANNS.ChapterIV.JetTopology.LinearTube.Powers.readback
#print axioms ANNS.ChapterIV.JetTopology.LinearTube.Powers.readback_other
#print axioms ANNS.ChapterIV.JetTopology.LinearTube.Powers.readback_cycle
#print axioms ANNS.ChapterIV.JetTopology.LinearTube.Powers.readback_class
#print axioms ANNS.ChapterIV.JetTopology.LinearTube.Powers.readback_off
#print axioms ANNS.ChapterIV.JetTopology.LinearTube.Powers.own_piece
#print axioms ANNS.ChapterIV.JetTopology.LinearTube.Powers.solves
#print axioms ANNS.ChapterIV.JetTopology.LinearTube.Powers.onDisc_zero
#print axioms ANNS.ChapterIV.JetTopology.LinearTube.Powers.choose
#print axioms ANNS.ChapterIV.JetTopology.LinearTube.Powers.right
#print axioms ANNS.ChapterIV.JetTopology.LinearTube.Powers.extend
#print axioms ANNS.ChapterIV.JetTopology.LinearTube.Powers.extend_projection
#print axioms ANNS.ChapterIV.JetTopology.LinearTube.Powers.recover
#print axioms ANNS.ChapterIV.JetTopology.LinearTube.Powers.vanish_other
#print axioms ANNS.ChapterIV.JetTopology.LinearTube.Powers.extend_restrict
#print axioms ANNS.ChapterIV.JetTopology.LinearTube.Powers.injective
#print axioms ANNS.ChapterIV.JetTopology.LinearTube.Powers.insertClass
#print axioms ANNS.ChapterIV.JetTopology.LinearTube.Powers.insert_at
#print axioms ANNS.ChapterIV.JetTopology.LinearTube.Powers.insert_cycles
#print axioms ANNS.ChapterIV.JetTopology.LinearTube.Powers.insert_injective
#print axioms ANNS.ChapterIV.JetTopology.LinearTube.Powers.coeffRow
#print axioms ANNS.ChapterIV.JetTopology.LinearTube.Powers.row_projection
#print axioms ANNS.ChapterIV.JetTopology.LinearTube.Powers.row_at
#print axioms ANNS.ChapterIV.JetTopology.LinearTube.Powers.row_piece
#print axioms ANNS.ChapterIV.JetTopology.LinearTube.Powers.extend_coeff
#print axioms ANNS.ChapterIV.JetTopology.LinearTube.LinearModel.weight
#print axioms ANNS.ChapterIV.JetTopology.LinearTube.LinearModel.weight_germ
#print axioms ANNS.ChapterIV.JetTopology.LinearTube.LinearModel.weight_insert
#print axioms ANNS.ChapterIV.JetTopology.LinearTube.LinearModel.weight_other
#print axioms ANNS.ChapterIV.JetTopology.WeightSystem.realize
#print axioms ANNS.ChapterIV.JetTopology.WeightSystem.realize_single
#print axioms ANNS.ChapterIV.JetTopology.WeightSystem.read
#print axioms ANNS.ChapterIV.JetTopology.WeightSystem.independent
#print axioms ANNS.ChapterIV.JetTopology.WeightSystem.bounded_support
#print axioms ANNS.ChapterIV.JetTopology.WeightSystem.tail_of_injective
#print axioms ANNS.ChapterIV.JetTopology.LinearTube.LinearModel.polynomial
#print axioms ANNS.ChapterIV.JetTopology.LinearTube.LinearModel.polynomial_single
#print axioms ANNS.ChapterIV.JetTopology.LinearTube.LinearModel.polynomial_weight
#print axioms ANNS.ChapterIV.JetTopology.LinearTube.LinearModel.polynomial_injective
#print axioms ANNS.ChapterIV.JetTopology.LinearTube.LinearModel.finite_tail
#print axioms ANNS.ChapterIV.JetTopology.WeightSystem.block
#print axioms ANNS.ChapterIV.JetTopology.WeightSystem.block_apply
#print axioms ANNS.ChapterIV.JetTopology.WeightSystem.read_block
#print axioms ANNS.ChapterIV.JetTopology.WeightSystem.outside
#print axioms ANNS.ChapterIV.JetTopology.WeightSystem.same
#print axioms ANNS.ChapterIV.JetTopology.WeightSystem.quotient
#print axioms ANNS.ChapterIV.JetTopology.LinearTube.LinearModel.weight_lift
#print axioms ANNS.ChapterIV.JetTopology.LinearTube.LinearModel.Partial
#print axioms ANNS.ChapterIV.JetTopology.LinearTube.LinearModel.part_finite
#print axioms ANNS.ChapterIV.JetTopology.LinearTube.LinearModel.assemble
#print axioms ANNS.ChapterIV.JetTopology.LinearTube.LinearModel.read_partial
#print axioms ANNS.ChapterIV.JetTopology.LinearTube.LinearModel.truncation_kernel
#print axioms ANNS.ChapterIV.JetTopology.LinearTube.LinearModel.parts
#print axioms ANNS.ChapterIV.JetTopology.LinearTube.LinearModel.parts_apply
#print axioms ANNS.ChapterIV.JetTopology.LinearTube.LinearModel.parts_eq
#print axioms ANNS.ChapterIV.JetTopology.LinearTube.LinearModel.readJet
#print axioms ANNS.ChapterIV.JetTopology.LinearTube.LinearModel.readJet_weight
#print axioms ANNS.ChapterIV.JetTopology.LinearTube.LinearModel.readJet_germ
#print axioms ANNS.ChapterIV.JetTopology.LinearTube.LinearModel.readJet_polynomial
#print axioms ANNS.ChapterIV.JetTopology.LinearTube.LinearModel.readJet_assemble
#print axioms ANNS.ChapterIV.JetTopology.LinearTube.LinearModel.readJet_zero
#print axioms ANNS.ChapterIV.JetTopology.LinearTube.LinearModel.full_test
#print axioms ANNS.ChapterIV.JetTopology.LinearTube.LinearModel.readJet_bijective
#print axioms ANNS.ChapterIV.JetTopology.LinearTube.LinearModel.readJet_continuous
#print axioms ANNS.ChapterIV.JetTopology.LinearTube.LinearModel.partial_separated
#print axioms ANNS.ChapterIV.JetTopology.LinearTube.LinearModel.assemble_continuous
#print axioms ANNS.ChapterIV.JetTopology.LinearTube.LinearModel.separated_of_finite
#print axioms ANNS.ChapterIV.JetTopology.LinearTube.LinearModel.stabilization
#print axioms ANNS.ChapterIV.JetTopology.LinearTube.LinearModel.finite_criterion
#print axioms ANNS.ChapterIV.JetTopology.LinearTube.LinearModel.moduleEquiv
#print axioms ANNS.ChapterIV.JetTopology.LinearTube.LinearModel.partsTVS
#print axioms ANNS.ChapterIV.JetTopology.LinearTube.LinearModel.partsTVS_apply
#print axioms ANNS.ChapterIV.JetTopology.LinearTube.LinearModel.criterion_3_7
#print axioms ANNS.ChapterIV.JetTopology.LinearTube.LinearModel.finite_at_center
#print axioms ANNS.ChapterIV.JetTopology.LinearTube.LinearModel.proposition_3_7_criterion
#print axioms ANNS.ChapterIV.JetTopology.LinearTube.LinearModel.polynomialAtCenter
#print axioms ANNS.ChapterIV.JetTopology.LinearTube.LinearModel.proposition_3_7_injective
#print axioms ANNS.ChapterIV.JetTopology.LinearTube.LinearModel.atCenter_cycle
#print axioms ANNS.ChapterIV.JetTopology.LinearTube.LinearModel.proposition_3_7_tail
#print axioms ANNS.ChapterIV.JetTopology.LinearTube.LinearModel.stable
#print axioms ANNS.ChapterIV.JetTopology.LinearTube.LinearModel.stable_apply
#print axioms ANNS.ChapterIV.JetTopology.LinearTube.LinearModel.stable_inverse
#print axioms ANNS.ChapterIV.JetTopology.LinearTube.LinearModel.stable_jet
#print axioms ANNS.ChapterIV.JetTopology.LinearTube.LinearModel.proposition_3_7
#print axioms ANNS.ChapterIV.JetTopology.JetSystem.JetChart.components
#print axioms ANNS.ChapterIV.JetTopology.JetSystem.JetChart.components_formal
#print axioms ANNS.ChapterIV.JetTopology.JetSystem.JetChart.coordinate_eq
#print axioms ANNS.ChapterIV.JetTopology.JetSystem.JetChart.components_bijective
#print axioms ANNS.ChapterIV.JetTopology.JetSystem.JetChart.componentsIso
#print axioms ANNS.ChapterIV.JetTopology.LinearTube.LinearModel.powerChart
#print axioms ANNS.ChapterIV.JetTopology.LinearTube.LinearModel.powerChart_compat
#print axioms ANNS.ChapterIV.JetTopology.LinearTube.LinearModel.powerChart_finite
#print axioms ANNS.ChapterIV.JetTopology.LinearTube.LinearModel.proposition_3_2
#print axioms ANNS.ChapterIV.JetTopology.LinearTube.LinearModel.completed_germ
#print axioms ANNS.ChapterIV.JetTopology.LinearTube.LinearModel.discard
#print axioms ANNS.ChapterIV.JetTopology.LinearTube.LinearModel.completed_polynomial
