module

public import ANNS.ChapterIII.CurvatureLowerBound
public import ANNS.ChapterIII.DolbeaultHilbert
public import ANNS.ChapterIII.CompactChernComplex

/-! # ANNS III.2.107. Constant lower bound in the graph norm of the smooth complex -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {n m k : ℕ}

namespace HolBundle

open Atlas Function Matrix Bundle GeometricDescent
open scoped CousinData.Vector Bundle

variable {A : Atlas X} {x : X} {r s t : ℕ}

variable {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    [TopologicalSpace (TotalSpace (H r) V)]

namespace Presentation

variable (P : Presentation A V r)

open Bidegree Bidegree.WithFrame
open scoped TensorProduct

variable {U T R : Opens X} {p q : ℕ}

open Bidegree.WithFrame.Connection Bidegree.FiberHodge OneOne
open scoped ComplexOrder ComplexConjugate

variable {P} {b : A.Pure n} (g : Fundamental.Metric b)

namespace Hodge

variable (P) (U : Opens X)

variable {P U}
open MeasureTheory HodgeVolume
variable {K : Set X}

variable (h : P.Metric)

open scoped InnerProductSpace
variable [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X] [T2Space X]


theorem embed_integral (v : Tests P p q) :
    (∫ x,(point g h v.val v.val x).re ∂dV g) = ‖embed g h p q v‖ ^ 2 := by
  rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ),embed_inner]
  exact integral_re (point_integrable g h (Or.inr (test_compact v)))

theorem constant_test (hg : g.Kahler) {c : ℝ} (hc : Bounds g h p (q+1) (fun _ ↦ c))
    (v : Tests P p (q+1)) :
    c * ‖embed g h p (q+1) v‖ ^ 2 ≤
      ‖embed g h p (q+2) (testD P p (q+1) v)‖ ^ 2 +
        ‖embed g h p q (testB g h p q v)‖ ^ 2 := by
  have he := weighted_test g h hg hc continuous_const v
  rw [integral_const_mul,embed_integral] at he
  rw [embed_norm_sq _ _ (testD _ _ _ v),embed_norm_sq _ _ (testB _ _ _ _ v)]
  exact he

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
