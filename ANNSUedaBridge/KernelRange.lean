module

public import ANNSUedaBridge.KernelGroup

/-! # ANNS IV.6.11. Exact image and injectivity in cohomology. -/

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

theorem exp_kernel (n : ℕ) (L : Picard C) :
    L ∈ (restrictionH C n).ker ↔
      ∃ x : (convergent C).HOne,x ∈ (restriction C n).ker ∧ Exp hc (Multiplicative.ofAdd x) = L := by
  change restrictionH C n L = 1 ↔ _
  rw [exists_lift hc]
  constructor
  · rintro ⟨ξ,rfl⟩
    exact ⟨includeH C n ξ,(restriction_zero _).mpr ⟨ξ,rfl⟩,(alpha_exp hc ξ).symm⟩
  rintro ⟨x,hx,rfl⟩
  obtain ⟨ξ,rfl⟩ := (restriction_zero x).mp (show restriction C n x = 0 from hx)
  exact ⟨ξ,alpha_exp hc ξ⟩

theorem exp_kernel_injective (hr : Rigid C) (n : ℕ) (x : (convergent C).HOne)
    (hx : x ∈ (restriction C n).ker) (he : Exp hc (Multiplicative.ofAdd x) = 1) :
    x = 0 := by
  apply cancel_kernel (n := n) hr x hx
  refine ((exp_iff hc x 1).mp he).trans ?_
  rw [map_one]
  rfl

end Logarithmic

end
end ANNS.ChapterIV.SmoothCurve
