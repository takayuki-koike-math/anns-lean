module

public import ANNSUedaBridge.KernelStable

/-! # ANNS IV.6.13. A nonzero additive kernel produces an explicit line bundle. -/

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


variable [T2Space X] (hc : IsCompact C) (hr : Rigid C)

include hc hr

theorem finite_witness (n : ℕ) (x : (convergent C).HOne)
    (hx : x ∈ (restriction C n).ker) (hne : x ≠ 0) :
    Exp hc (Multiplicative.ofAdd x) ≠ 1 ∧ restrictionH C n (Exp hc (Multiplicative.ofAdd x)) = 1 :=
  ⟨fun e => hne (exp_kernel_injective hc hr n x hx e),
    (exp_kernel hc n _).mpr ⟨x,hx,rfl⟩⟩

theorem restriction_injective_iff (n : ℕ) :
    Injective (restrictionH C n) ↔ Injective (restriction C n) := by
  rw [injective_iff_map_eq_one,injective_iff_map_eq_zero]
  constructor
  · intro h x hx
    apply exp_kernel_injective hc hr n x hx
    exact h _ ((exp_kernel hc n _).mpr ⟨x,hx,rfl⟩)
  intro h L hL
  obtain ⟨x,hx,rfl⟩ := (exp_kernel hc n L).mp hL
  rw [h x hx]
  exact map_one (Exp hc)

end Logarithmic

end
end ANNS.ChapterIV.SmoothCurve
