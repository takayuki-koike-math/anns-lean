module

public import ANNS.ChapterII.PrimitiveScalarBridge
public import ANNS.ChapterI.HurewiczArc

/-! # ANNS II.3.84. Comparison on the faces of a smooth edge and the corresponding continuous path. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.Primitive

open OrderedCech.TopologicalComparison OrderedCech.Comparison
open OrderedCech.TopologicalComparison.DegreeOne
open SmoothSingular Bundle NativeIdentityFlat NativeIdentityCanonical
open scoped ContDiff Manifold Simplicial
attribute [local instance] OrderedCech.has_ext

open ANNS.AlgebraicTopology ANNS.AlgebraicTopology.Hurewicz
variable (E : Type) {M : TopCat.{0}} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ChartedSpace E M] {κ : Type} (U : κ → Opens M)


theorem ordinary_zero (s : Simplex E M 0) :
    ordinary s = TopCat.toSSetObj₀Equiv.symm (s.val SimplexCurrents.zeroPoint) := by
  apply ULift.ext
  apply TopCat.hom_ext
  apply ContinuousMap.ext
  intro t
  exact congrArg s.val (Subtype.ext (Subsingleton.elim _ _))

theorem edge_value (σ : Simplex E M 1) (i : κ) (h : ∀ x, σ.val x ∈ U i)
    (c : ComplexCycles M) (v : M → ℂ)
    (hv : ∀ {x y : M} (p : Path x y), Set.range p ⊆ U i →
      c.val (pathSimplex p) = v x - v y) :
    c.val (ordinary σ) = v (vertex E σ 1) - v (vertex E σ 0) := by
  let p := arc (ordinary σ)
  have hp : Set.range p ⊆ U i := by
    rintro _ ⟨t,rfl⟩
    exact h _
  have ht : atTime (ordinary σ) 1 = vertex E σ 0 := by
    apply TopCat.toSSetObj₀Equiv.symm.injective
    rw [← pathSimplex_target p,pathSimplex_arc,← ordinary_face,ordinary_zero]
    rfl
  have hs : atTime (ordinary σ) 0 = vertex E σ 1 := by
    apply TopCat.toSSetObj₀Equiv.symm.injective
    rw [← pathSimplex_source p,pathSimplex_arc,← ordinary_face,ordinary_zero]
    rfl
  have e := hv p hp
  rw [show pathSimplex p = ordinary σ from pathSimplex_arc _,hs,ht] at e
  exact e

end ANNS.ChapterII.Primitive
