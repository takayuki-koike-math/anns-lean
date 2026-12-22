module

public import ANNSUedaBridge.GermExponential
public import ANNSUedaBridge.AmbientSheaves

/-! # ANNS IV.6.10. Normalized exponential on convergent ambient germs. -/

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
namespace AnalyticGerm
variable {x : X} {D : Set X} {f : X → ℂ} {z : ℂ} {U : Opens C}

open Line.InfinitesimalLayer
variable {a : ∀ p : U, Stalk p.val.val}

def constant (x : X) : ℂ →+* Stalk x := holomorphicConstant 𝓘(ℂ,ℂ × ℂ) {x}

def period : ℂ := 2 * (Real.pi : ℂ) * Complex.I

theorem period_ne : period ≠ 0 :=
  mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero

omit [IsManifold 𝓘(ℂ,ℂ × ℂ) ∞ X] in
theorem cancel_left (a : Stalk x) :
    constant x normalization * (constant x period * a) = a := by
  rw [← mul_assoc,← map_mul,show normalization = period⁻¹ from rfl,inv_mul_cancel₀ period_ne,
    map_one,one_mul]

omit [IsManifold 𝓘(ℂ,ℂ × ℂ) ∞ X] in
theorem cancel_right (a : Stalk x) :
    constant x period * (constant x normalization * a) = a := by
  rw [mul_left_comm,cancel_left]

theorem regular_const (z : ℂ) :
    Regular (Subtype.val : C → X) (U := U) (fun p : U => constant p.val.val z) :=
  fun _ => ⟨univ,isOpen_univ,trivial,fun _ => z,contMDiffOn_const,fun _ _ => rfl⟩

def exponential (x : X) : Stalk x →+ Star x where
  toFun a := Additive.ofMul (exp_unit (constant x period * a)).unit
  map_zero' := Additive.toMul.injective (Units.ext
    ((congrArg exp (mul_zero _)).trans (exp_zero x)))
  map_add' a b := Additive.toMul.injective (Units.ext
    ((congrArg exp (mul_add (constant x period) a b)).trans (exp_add _ _)))

theorem exp_val (a : Stalk x) : (exponential x a).toMul.val = exp (constant x period * a) := rfl

theorem regular_exp (h : (convergent C).pred a) :
    (along C).pred (U := U) (fun p => exponential p.val.val (a p)) := by
  have ha : Regular (Subtype.val : C → X) a := h
  exact (Regular.mul (regular_const period) ha).postcomp Complex.exp (fun _ => analyticAt_cexp)

def expH (C : Set X) : (convergent C).HOne →+ (along C).HOne :=
  (convergent C).induce (along C) (fun p : C => exponential p.val) regular_exp

end AnalyticGerm

end
end ANNS.ChapterIV.SmoothCurve
