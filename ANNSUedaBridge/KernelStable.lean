module

public import ANNSUedaBridge.KernelLinear

/-! # ANNS IV.6.13. Stabilization of the linear kernels by the descending chain condition. -/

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


def kernelTower (C : Set X) : ℕ →o (Submodule ℂ (convergent C).HOne)ᵒᵈ where
  toFun n := OrderDual.toDual (LinearMap.ker (linearRestriction C n))
  monotone' := fun _ _ h x hx => lower_restriction x h hx

theorem kernel_stable (hf : FiniteDimensional ℂ (convergent C).HOne) :
    ∃ n,(restriction C n).ker = Kfor C := by
  obtain ⟨n,h⟩ := IsArtinian.monotone_stabilizes (kernelTower C)
  refine ⟨n,le_antisymm ?_ (fun x hx => (mem_Kfor x).mp hx n)⟩
  intro x hx
  apply (mem_Kfor x).mpr
  intro m
  have e : LinearMap.ker (linearRestriction C n) = LinearMap.ker (linearRestriction C (max n m)) :=
    congrArg OrderDual.ofDual (h _ (le_max_left n m))
  apply lower_restriction x (le_max_right n m)
  change x ∈ LinearMap.ker (linearRestriction C (max n m))
  rw [← e]
  exact hx

end Logarithmic

end
end ANNS.ChapterIV.SmoothCurve
