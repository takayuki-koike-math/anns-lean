module

public import ANNS.ChapterIII.FiberCriticalCocycle

/-! # ANNS III.2.207–208. The finite coboundaries as cocycles on triple intersections. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2150000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.FiberExpansion.Sharp

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6200
open ANNS.ChapterII OrderedCech OrderedCech.Comparison OrderedCech.TopologicalComparison
open Set Function
open scoped Topology
attribute [local instance] OrderedCech.has_ext
open UedaEstimate UedaEstimate.Cech
variable {X : TopCat.{0}} {I J G : Type} [AddCommGroup G]
variable {U : I → Opens X} {V : J → Opens X}
variable {a b : Edges U Torus}
open Laurent ComplexGeometry Filter
variable {A D : Opens ℂ} {W Z : Opens X} {B : Atlas X} {x : X} {w : ℂ}
variable {F G : X → ℂ → ℂ} {n : ℤ}
variable {F₁ F₂ : I → I → X → ℂ → ℂ} {l : I → I → X → ℂ}
variable {b₀ : ℤ → I → X → ℂ}
variable {δ : ℕ → ℝ} {k : ℕ → ℕ} {ρ R S : ℝ} {m : ℕ}
variable {i j : I} {v : ℝ} {t : ℕ → ℝ}

theorem finite_cocycle (B : Atlas X) (A : Opens ℂ) (ha : Closed a)
    (t : ℕ → ℝ) (L : Finset ℕ) : Overlap.Cocycle B a A (truncation a t L) := by
  refine ⟨finite_hol B A _ _ _,?_⟩
  intro i j l x hi hj hl w _
  unfold truncation
  rw [← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
  exact Finset.sum_eq_zero fun m _ => cocycle_term ha t m i j l x hi hj hl w

end ANNS.ChapterIII.FiberExpansion.Sharp
