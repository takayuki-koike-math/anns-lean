module

public import ANNSUedaBridge.HomogeneousLinear
public import ANNSUedaBridge.MonomialDetection

/-! # ANNS IV.3.7. Coefficient extraction of the extended cocycle -/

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

omit [T2Space X] [SecondCountableTopology X] in
theorem expand_other (r : Radial A) (y : ℂ) (n m : ℕ) (v : m ≠ n) :
    expand A (fun w => y * w^n) m = 0 := by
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
  exact (congrFun e (m:ℤ)).trans (ite_eq_right (by exact_mod_cast v))

include r in
theorem readback (z : rows P u p n) :
    coefficients A (poly P u p z) n = entries P u p z := by
  funext i j x
  exact Monomial.expand_power r _ n

include r in
theorem readback_other (z : rows P u p n) (v : m ≠ n) :
    coefficients A (poly P u p z) m = 0 := by
  funext i j x
  exact expand_other r _ n m v

theorem readback_cycle (z : rows P u p n) :
    Twist.writeOne B (basis P u p n) ((cycle P u p A z).hol.twist r n) = z.val := by
  apply Twist.one_ext B (basis P u p n)
  intro i j x
  rw [Twist.writeOne_eval,readback P u r p z]
  rfl

theorem readback_class (z : rows P u p n) :
    Line.coeff P u h r p l (onDisc P u h r p n z) n = projection P u p l n z := by
  rw [onDisc_apply,coeff_formula,proj_eq]
  unfold coeffClass Overlap.Cocycle.coefficientClass Twist.derived
  have e := readback_cycle P u r p z
  unfold CechOne.derived
  congr 2

end Powers
end LinearTube
end
end ANNS.ChapterIV.JetTopology
