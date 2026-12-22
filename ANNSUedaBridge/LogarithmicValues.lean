module

public import ANNSUedaBridge.LogarithmicMap

/-! # ANNS IV.6.10. The value set, its nonemptiness and its vanishing criterion. -/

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

theorem alpha_down (ξ : (power C (n+1)).HOne) :
    alphaH C n (down C n ξ) = alphaH C (n+1) ξ :=
  congrArg (expH C) (include_down ξ)

theorem values_nonempty (L : Picard C) :
    (values L n).Nonempty ↔ restrictionH C n L = 1 := by
  rw [trivial_iff]
  constructor
  · rintro ⟨_,ξ,h,_⟩
    exact ⟨ξ,h⟩
  rintro ⟨ξ,h⟩
  exact ⟨_,ξ,h,rfl⟩

/-- Vanishing for some logarithmic lift is equivalent to finite triviality one step higher. -/
theorem zero_mem_values (L : Picard C) :
    0 ∈ values L n ↔ restrictionH C (n+1) L = 1 := by
  rw [trivial_iff]
  constructor
  · rintro ⟨ξ,hξ,h⟩
    obtain ⟨η,rfl⟩ := (obstruction_zero ξ).mp h
    exact ⟨η,(alpha_down η).symm.trans hξ⟩
  rintro ⟨η,h⟩
  exact ⟨down C n η,(alpha_down η).trans h,(obstruction_zero _).mpr ⟨η,rfl⟩⟩

theorem zero_mem_atlas (A : Atlas C) :
    0 ∈ values A.classOf n ↔ A.line.JetTrivial C (n+1) :=
  (zero_mem_values _).trans (restriction_one A)

theorem nonempty_atlas (A : Atlas C) :
    (values A.classOf n).Nonempty ↔ A.line.JetTrivial C n :=
  (values_nonempty _).trans (restriction_one A)

end Logarithmic

end
end ANNS.ChapterIV.SmoothCurve
