module

public import ANNSUedaBridge.KernelFiniteTest

/-! # ANNS IV.6.13. A nontrivial bundle for every fixed order in the infinite-dimensional case. -/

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

/-- No separation hypothesis on the source is needed for this conclusion. -/
theorem infinite_test (hs : ¬ FiniteDimensional ℂ (convergent C).HOne)
    (n : ℕ) (hfin : FiniteDimensional ℂ (jets C n).HOne) :
    ∃ L : Picard C,L ≠ 1 ∧ restrictionH C n L = 1 := by
  by_contra! h
  apply hs
  apply FiniteDimensional.of_injective (f := linearRestriction C n)
  apply (restriction_injective_iff hc hr n).mp
  apply (injective_iff_map_eq_one (restrictionH C n)).mpr
  intro L hl
  exact by_contradiction (fun e => h L e hl)

theorem infinite_atlas (hs : ¬ FiniteDimensional ℂ (convergent C).HOne)
    (n : ℕ) (hfin : FiniteDimensional ℂ (jets C n).HOne) :
    ∃ A : Atlas C,¬ A.line.TrivialNear C ∧ A.line.JetTrivial C n := by
  obtain ⟨L,h1,h2⟩ := infinite_test hc hr hs n hfin
  obtain ⟨A,rfl⟩ := Quotient.exists_rep L
  exact ⟨A,fun e => h1 (A.class_eq_one.mpr e),(restriction_one A).mp h2⟩

end Logarithmic

end
end ANNS.ChapterIV.SmoothCurve
