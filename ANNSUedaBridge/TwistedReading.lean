module

public import ANNSUedaBridge.PolynomialInclusion

/-! # ANNS IV.3.7. Extracting a projected weight from a holomorphic cocycle -/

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

variable {n : ℕ}
open Overlap

variable (c : Overlap.Cocycle B (adjust a u) A F)

def coeffRow (r : Radial A) (n : ℕ) (c : Overlap.Cocycle B (adjust a u) A F) :
    rows P u p n :=
  ⟨Twist.writeOne B (basis P u p n) (c.hol.twist r n),
    Twist.closed B (basis P u p n) (cover P) (basis_presents P u p n)
      (c.hol.twist r n) (c.relation r n)⟩

theorem row_projection (n : ℕ) :
    projection P u p l n (coeffRow P u p r n c) = coeffClass P u r p c n := by
  rw [proj_eq]
  rfl

theorem row_at (n : ℕ) (hi : x ∈ P.U i) (hj : x ∈ P.U j) :
    entries P u p (coeffRow P u p r n c) i j x = coefficients A F n i j x :=
  Twist.writeOne_eval B (basis P u p n) (c.hol.twist r n) (i:=i) (j:=j) ⟨x,hi,hj⟩

theorem row_piece (n : ℕ) :
    onDisc P u h r p n (coeffRow P u p r n c) =
      firstClass P u h r p (Monomial.hol P u c r n) := by
  change projectLinear P A (toCycle P u h r p (cycle P u p A (coeffRow P u p r n c))) =
    projectLinear P A (toCycle P u h r p (Monomial.hol P u c r n))
  refine congrArg (projectLinear P A) ?_
  apply Scalar.ext_cycle
  intro i j y hi hj
  rw [evaluate P u h r p _ hi hj,Scalar.entry_eq _ _ _ hi hj]
  refine Eq.trans ?_ (read_write_one P u h r p (Monomial.hol P u c r n).hol i j ⟨y,hi,hj⟩).symm
  exact congrArg (fun v => v * coord P u i y ^ n) (row_at P u r p c n hi.2 hj.2)

theorem extend_coeff (n : ℕ) :
    extend P u h r p l n (coeffClass P u r p c n) =
      firstClass P u h r p (Monomial.hol P u c r n) := by
  rw [← row_projection P u r p l c n,extend_projection,row_piece]

end Powers
end LinearTube
end
end ANNS.ChapterIV.JetTopology
