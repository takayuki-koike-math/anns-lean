module

public import ANNSUedaBridge.MonomialCocycle

/-! # ANNS IV.3.4. Detection of a homogeneous cohomology class by (241) -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 620000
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

namespace Monomial
open Overlap

theorem expand_power (r : Radial A) (y : ℂ) (n : ℕ) :
    expand A (fun w => y * w^n) n = y := by
  let g := fun w : ℂ => y * w^n
  let f := fun k : ℤ => if k = (n : ℤ) then y else 0
  have hg : AnalyticOnNhd ℂ g A :=
    fun _ _ => analyticAt_const.mul (analyticAt_id.pow n)
  have e : expand A g = f := by
    apply (r.series hg r.base).unique _ r.base.1
    intro w _
    have t := hasSum_single (f:=fun k => f k * w^k) (n:ℤ)
      (fun k hk => by simp only [f,ite_eq_right hk,zero_mul])
    simpa only [g,f,ite_true,zpow_natCast] using t
  exact (congrFun e (n:ℤ)).trans (ite_eq_left rfl)

omit [T2Space X] [SecondCountableTopology X] in
theorem reads (n : ℕ) (r : Radial A) :
    coefficients A (piece A F n) n = coefficients A F n := by
  funext i j x
  exact expand_power r _ n

theorem germ_iff (i n : ℕ) (c : Overlap.Cocycle B (adjust a u) (stageDisc i) F) :
    germ P i (firstClass P u h (radial i) p (hol P u c (radial i) n)) = 0 ↔
      Line.coeff P u h (radial i) p l (firstClass P u h (radial i) p c) n = 0 := by
  rw [coeff_formula]
  change _ ↔ c.coefficientClass (cover P) (adjust_closed p.closed u) (radial i) n = 0
  rw [c.coefficient_zero]
  constructor
  · intro e
    obtain ⟨j,w,hj⟩ := (LinearTube.vanishes P i _).mp e
    have hc := (allZero_iff P u (radial i) p (hol P u c (radial i) n)).mp
      (necessary_after P u h (radial i) p _ (radial j) (nested w) hj) n
    rwa [reads P n (radial i)] at hc
  · intro e
    rw [(first_zero P u h (radial i) p _).mpr (solves P u n e),map_zero]

end Monomial
end LinearTube
end
end ANNS.ChapterIV.JetTopology
