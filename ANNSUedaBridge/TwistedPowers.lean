module

public import ANNSUedaBridge.TwistedLeray
public import ANNSUedaBridge.TwistedScalars
public import ANNSUedaBridge.MonomialCocycle

/-! # ANNS IV.3.7. The sheaves of negative powers of the given line bundle -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 880000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false
open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
open ANNS.ChapterIII ANNS.ChapterIII.FiberExpansion ANNS.ChapterIII.FiberExpansion.Line
namespace LinearTube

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
attribute [local instance] oneScalars


namespace Powers
open PolynomialLift
local notation "S₀" => Line.baseSpace (B := B)

abbrev Group (n : ℕ) := Serre.Group B (powerSheaf P u p n) 1

omit [T2Space X] [SecondCountableTopology X] in
theorem rank (n : ℕ) : Modules.Invertible (powerSheaf P u p n) :=
  Twist.invertible B (cover P) (closed_power (adjust_closed p.closed u) (-(n:ℤ)))

theorem finite [CompactSpace X] (n : ℕ) : FiniteDimensional ℂ (Group P u p n) :=
  PolynomialLift.finite B (rank P u p n)

abbrev basis (n : ℕ) (i : P.I) : Frame (powerSheaf P u p n) (P.U i) :=
  Twist.frames B (cover P) (closed_power (adjust_closed p.closed u) (-(n:ℤ))) i

omit [T2Space X] [SecondCountableTopology X] in
theorem basis_presents (n : ℕ) :
    Presents (R := B.object) (basis P u p n) (cover P) (Sharp.twist (adjust a u) n) :=
  Twist.presented B (cover P) (closed_power (adjust_closed p.closed u) (-(n:ℤ)))

include l in
theorem leray (n : ℕ) : OrderedCech.Leray (CechOne.ab (powerSheaf P u p n)) P.U :=
  PolynomialLift.leray B (rank P u p n) (cover P) (stein_base P l)

abbrev rows (n : ℕ) :=
  let _ := PolynomialLift.models B (rank P u p n)
  PolynomialLift.cycles B S₀ (powerSheaf P u p n) P.U

def projection (l : PlaneCover P) (n : ℕ) : rows P u p n →ₗ[ℂ] Group P u p n :=
  let _ := PolynomialLift.models B (rank P u p n)
  PolynomialLift.project B _ S₀ (leray P u p l n)

theorem onto (n : ℕ) : Surjective (projection P u p l n) := by
  let _ := PolynomialLift.models B (rank P u p n)
  exact PolynomialLift.onto B _ S₀ (leray P u p l n)

theorem proj_eq (n : ℕ) (z : rows P u p n) :
    projection P u p l n z =
      CechOne.derived (powerSheaf P u p n) (cover P) z.val z.property := by
  let _ := PolynomialLift.models B (rank P u p n)
  exact PolynomialLift.project_eq B _ S₀ (leray P u p l n) z

end Powers
end LinearTube
end
end ANNS.ChapterIV.JetTopology
