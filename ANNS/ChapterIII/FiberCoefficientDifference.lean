module

public import ANNS.ChapterIII.FiberPeriodicPrimitive
public import ANNS.ChapterIII.FiberCoefficientClass

/-! # ANNS III.2. Equality of all coefficient classes and coefficientwise solvability for a difference. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1890000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.FiberExpansion.Overlap

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6200
open ANNS.ChapterII OrderedCech OrderedCech.Comparison OrderedCech.TopologicalComparison
open Set Function
open scoped Topology
attribute [local instance] OrderedCech.has_ext
open UedaEstimate UedaEstimate.Cech
variable {X : TopCat.{0}} {I J G : Type} [AddCommGroup G]
variable {U : I → Opens X} {V : J → Opens X}
variable {a b : Edges U Torus} {f g : I → X → ℂ}
open Laurent ComplexGeometry Filter
variable {A D : Opens ℂ} {W Z : Opens X} {B : Atlas X} {x : X} {w : ℂ}
variable {F G : X → ℂ → ℂ} {s t : I → X → ℂ → ℂ} {n : ℤ}
variable {F₁ F₂ : I → I → X → ℂ → ℂ} {l : I → I → X → ℂ}
variable {b₀ : ℤ → I → X → ℂ}
attribute [local instance] realModule
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {φ : Class X ℝ →ₗ[ℝ] E} {d R : ℝ} {c : Class X Torus}
variable {m : ℕ} {i : I}

theorem Pairwise.difference (f : Pairwise B U A F₁) (g : Pairwise B U A F₂) :
    Pairwise B U A (fun i j x w => F₁ i j x w - F₂ i j x w) :=
  fun i j => (f i j).sub (g i j)

theorem Cocycle.equivalent (hu : iSup U = ⊤) (ha : Closed a)
    (f : Cocycle B a A F₁) (g : Cocycle B a A F₂) (r : Radial A) :
    (∀ n, f.coefficientClass hu ha r n = g.coefficientClass hu ha r n) ↔
      CoefficientsVanish B a A (fun i j x w => F₁ i j x w - F₂ i j x w) := by
  refine forall_congr' fun n => (f.coefficient_eq hu ha g r r n).trans ?_
  have k (i j : I) (x : X) (hi : x ∈ U i) (hj : x ∈ U j) :
      coefficients A (fun i j x w => F₁ i j x w - F₂ i j x w) n i j x =
        coefficients A F₁ n i j x - coefficients A F₂ n i j x :=
    ((r.series (f.hol.fiber hi hj) r.base).sub
      (r.series (g.hol.fiber hi hj) r.base)).recover r.base.1 n
  constructor
  · rintro ⟨v,p,t⟩
    exact ⟨v,p,fun i j x hi hj => (t i j x hi hj).trans (k i j x hi hj).symm⟩
  rintro ⟨v,p,t⟩
  exact ⟨v,p,fun i j x hi hj => (t i j x hi hj).trans (k i j x hi hj)⟩

end ANNS.ChapterIII.FiberExpansion.Overlap
