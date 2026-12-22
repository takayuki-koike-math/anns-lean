module

public import ANNS.ChapterIII.FiberScalarTopology
public import ANNS.ChapterIII.FiberSharpExamples

/-! # ANNS III.2.207–209. Topology (218) for the total space of a framed line bundle. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2690000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.FiberExpansion.Line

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
variable (u : P.I → Torus) {z : Total V} {a : Edges P.U Torus}
variable {i j : P.I}
open scoped ANNS.ChapterIII.SectionTopology
variable [T2Space X] [SecondCountableTopology X]
variable (h : P.IsUnitaryFlat) (r : Radial A)
variable {F G : P.I → P.I → X → ℂ → ℂ} {s : P.I → X → ℂ → ℂ}
variable (p : Represents P a)
open Sharp OrderedCech.TopologicalComparison Kazama
variable {ρ R S : ℝ}
variable (q : Critical (adjust a u) A ρ)

abbrev Cycles (A : Opens ℂ) := Scalar.cycles P.total (complex P) (patch P A)

abbrev cycleTopology (A : Opens ℂ) : TopologicalSpace (Cycles P A) :=
  Scalar.cycleTopology P.total (complex P) (patch P A)

abbrev oneTopology (A : Opens ℂ) : TopologicalSpace (HOne P A) :=
  Scalar.oneTopology P.total (complex P) (domain P A)

abbrev project (A : Opens ℂ) : Cycles P A →+ HOne P A :=
  Scalar.classMap P.total (complex P) (patch_cover P A)

def toCycle (f : Overlap.Cocycle B (adjust a u) A F) : Cycles P A :=
  Scalar.cycle P.total (complex P) _ (closed P u h r p f)

theorem project_apply (f : Overlap.Cocycle B (adjust a u) A F) :
    project P A (toCycle P u h r p f) = firstClass P u h r p f := rfl

theorem project_continuous [Countable P.I] (A : Opens ℂ) :
    let _ := cycleTopology P A
    let _ := oneTopology P A
    Continuous (project P A) :=
  Scalar.classMap_continuous P.total (complex P) (patch_cover P A)

theorem project_quotient [Countable P.I] (l : Leray P A) :
    let _ := cycleTopology P A
    let _ := oneTopology P A
    Topology.IsQuotientMap (project P A) :=
  Scalar.classMap_quotient P.total (complex P) (patch_cover P A) l

theorem restrictOne_continuous (d : D ≤ A) :
    let _ := oneTopology P A
    let _ := oneTopology P D
    Continuous (restrictOne P d) :=
  Scalar.restriction_continuous P.total (complex P) (domain_mono P d)

attribute [local instance] oneScalars

theorem one_tvs (A : Opens ℂ) :
    let _ := oneTopology P A
    IsTopologicalAddGroup (HOne P A) ∧ ContinuousSMul ℂ (HOne P A) :=
  Scalar.one_tvs P.total (complex P) (domain P A)

end ANNS.ChapterIII.FiberExpansion.Line
