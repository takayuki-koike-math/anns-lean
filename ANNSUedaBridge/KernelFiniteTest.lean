module

public import ANNSUedaBridge.KernelWitness

/-! # ANNS IV.6.13. Finite-dimensional H¹ and detection by a single finite jet. -/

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

open scoped Line.GlobalJet
variable (hf : ∀ n,FiniteDimensional ℂ (Space C n))
include hc hf

theorem finite_injective (hs : FiniteDimensional ℂ (convergent C).HOne) :
    Line.FPLB C ↔ ∃ n,Injective (restrictionH C n) := by
  rw [fplb_iff_bot hc hf]
  constructor
  · intro h
    obtain ⟨n,e⟩ := kernel_stable hs
    refine ⟨n,(restriction_injective_iff hc (rigid_of_finite (hf 0)) n).mpr ?_⟩
    apply (injective_iff_map_eq_zero (restriction C n)).mpr
    intro x hx
    have a : x ∈ (restriction C n).ker := hx
    rw [e,h] at a
    exact a
  rintro ⟨n,h⟩
  have hi := (restriction_injective_iff hc (rigid_of_finite (hf 0)) n).mp h
  refine bot_unique (fun x hx => ?_)
  exact hi (((mem_Kfor x).mp hx n).trans (map_zero (restriction C n)).symm)

theorem finite_test (hs : FiniteDimensional ℂ (convergent C).HOne) (h : Line.FPLB C) :
    ∃ n,∀ L : Picard C,restrictionH C n L = 1 ↔ L = 1 := by
  obtain ⟨n,hn⟩ := (finite_injective hc hf hs).mp h
  exact ⟨n,fun L => ⟨fun e => hn (e.trans (map_one _).symm),fun e => e.symm ▸ map_one _⟩⟩

end Logarithmic

end
end ANNS.ChapterIV.SmoothCurve
