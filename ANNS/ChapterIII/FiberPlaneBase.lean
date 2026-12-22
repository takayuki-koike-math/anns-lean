module

public import ANNS.ChapterIII.FiberBaseCoordinate
public import ANNS.ChapterIII.FiberOnlyConstant

/-! # ANNS III.2.209. Continuous scalar coordinates on the base of a line bundle. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2570000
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
variable {m : ℕ} (l : PlaneCover P)
open ANNS.NonnegativeCohomology ANNS.ChapterIII.Bumping
open scoped ANNS.ChapterIII.SectionTopology.Cech
attribute [local instance] Scalar.models
open Kazama

abbrev BaseOne (B : ComplexGeometry.Atlas X) := Scalar.GlobalOne B
abbrev BaseCycles := Scalar.cycles B (baseSpace (B := B)) P.U
abbrev baseTopology : TopologicalSpace (BaseCycles P) :=
  Scalar.cycleTopology B (baseSpace (B := B)) P.U

theorem global_leray (l : PlaneCover P) :
    OrderedCech.Leray (Scalar.ab B (baseSpace (B := B))) P.U := by
  let S := baseSpace (B := B)
  exact Bumping.leray (X := OkaSpace.analytic S) (M := Scalar.unitSheaf B)
    (OkaSpace.analytic S).coherent (fun i => Bump.stein_on_open S (stein_base P l i)) (cover P)

abbrev baseProjection (l : PlaneCover P) : BaseCycles P →ₗ[ℂ] BaseOne B :=
  Scalar.globalClass B _ (global_leray P l)

theorem base_surjective : Surjective (baseProjection P l) :=
  Scalar.globalClass_onto B _ (global_leray P l)

abbrev BaseBasis (l : PlaneCover P) :=
  Scalar.BasisOne B _ (global_leray P l)

theorem base_quotient [Countable P.I] (w : BaseBasis P l) :
    let _ := baseTopology P
    Topology.IsQuotientMap (baseProjection P l) := by
  let := w.finite
  exact Scalar.globalClass_quotient B _ (global_leray P l)

variable [CompactSpace X] [ConnectedSpace X]
variable {b : B.Pure 1} (k : Elliptic.CanonicalZero b)

include k in
theorem base_basis : Nonempty (BaseBasis P l) := by
  obtain ⟨f,e⟩ := Elliptic.scalarDimension b k
  exact Scalar.exists_basis B _ (global_leray P l) f e

end ANNS.ChapterIII.FiberExpansion.Line
