module

public import ANNSUedaBridge.KernelRange

/-! # ANNS IV.6.11. Exponentiation identifies the finite restriction kernels. -/

@[expose] public section
open Set Filter Function CategoryTheory
open scoped Topology Manifold ContDiff
open Ueda Ueda.Geometry Ueda.Formal TopologicalSpace
namespace ANNS.ChapterIV.SmoothCurve
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 4820
variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] {C : Set X} {p : X}


open ANNS.ChapterIV.GermCohomology
open Line.InfinitesimalLayer AnalyticGerm FormalCoefficient
set_option maxHeartbeats 180000
set_option Elab.async false
namespace Logarithmic
variable {m n : ℕ} {U : Opens C} {a : ∀ p : U, Stalk p.val.val} {I : Type} {T : I → Opens C}

variable {p : C}

open AnalyticPicard

open Line.GlobalJet

variable [T2Space X] (hc : IsCompact C)

include hc

/-- Formula (306) under the precise rigidity used in the proof. -/
def formula_306 (hr : Rigid C) (n : ℕ) :
    Multiplicative (restriction C n).ker ≃* (restrictionH C n).ker :=
  subgroupIso _ _ (Exp hc) (exp_kernel hc n) (exp_kernel_injective hc hr n)

theorem formula_306_apply (hr : Rigid C) (n : ℕ) (x : Multiplicative (restriction C n).ker) :
    (formula_306 hc hr n x).val = Exp hc (Multiplicative.ofAdd x.toAdd.val) :=
  subgroupIso_apply _ _ (Exp hc) (exp_kernel hc n) (exp_kernel_injective hc hr n) x

/-- IV.6.11 for an arbitrary compact reduced curve in a smooth surface. -/
def proposition_6_11 (hr : ReducedAnalyticCurve C) (n : ℕ) :
    Multiplicative (restriction C n).ker ≃* (restrictionH C n).ker :=
  formula_306 hc (rigid_curve hr hc) n

theorem proposition_6_11_apply (hr : ReducedAnalyticCurve C) (n : ℕ)
    (x : Multiplicative (restriction C n).ker) :
    (proposition_6_11 hc hr n x).val = Exp hc (Multiplicative.ofAdd x.toAdd.val) :=
  formula_306_apply hc (rigid_curve hr hc) n x

theorem unique_exp (hr : Rigid C) {x y : (convergent C).HOne}
    (hx : restriction C n x = 0) (hy : restriction C n y = 0)
    (e : Exp hc (Multiplicative.ofAdd x) = Exp hc (Multiplicative.ofAdd y)) : x = y := by
  apply sub_eq_zero.mp
  apply exp_kernel_injective hc hr n
  · change restriction C n (x-y) = 0
    rw [map_sub,hx,hy,sub_zero]
  · exact (map_div (Exp hc) (Multiplicative.ofAdd x) (Multiplicative.ofAdd y)).trans
      (div_eq_one.mpr e)

end Logarithmic

end
end ANNS.ChapterIV.SmoothCurve
