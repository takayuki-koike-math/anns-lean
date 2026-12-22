module

public import ANNSUedaBridge.MonomialReadback

/-! # ANNS IV.3.7. Vanishing of the homogeneous lift exactly on the boundaries -/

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

theorem readback_off (z : rows P u p n) (v : m ≠ n) :
    Line.coeff P u h r p l (onDisc P u h r p n z) m = 0 := by
  rw [onDisc_apply,coeff_formula]
  apply ((cycle P u p A z).coefficient_zero (cover P) (adjust_closed p.closed u) r m).mpr
  rw [readback_other P u r p z v]
  refine ⟨0,fun _ _ _ => analyticAt_const,?_⟩
  intro i j x hi hj
  simp only [Pi.zero_apply,mul_zero,sub_zero]

include r in
theorem own_piece (z : rows P u p n) :
    Monomial.piece A (poly P u p z) n = poly P u p z := by
  funext i j x w
  unfold Monomial.piece poly
  exact congrArg (fun v => v * w^n) (Monomial.expand_power r (entries P u p z i j x) n)

include r in
theorem solves (z : rows P u p n)
    (e : SolvableAt B (adjust a u) n (coefficients A (poly P u p z) n)) :
    Overlap.Exact B (adjust a u) A (poly P u p z) := by
  have t := Monomial.solves P u n e
  rwa [own_piece P u r p z] at t

include l in
theorem onDisc_zero (z : rows P u p n) :
    onDisc P u h r p n z = 0 ↔ projection P u p l n z = 0 := by
  rw [← readback_class P u h r p l z,onDisc_apply,coeff_formula]
  refine ⟨fun y => necessary P u h r p _ y n,fun k => ?_⟩
  exact (first_zero P u h r p _).mpr (solves P u r p z
    (((cycle P u p A z).coefficient_zero (cover P) (adjust_closed p.closed u) r n).mp k))

end Powers
end LinearTube
end
end ANNS.ChapterIV.JetTopology
