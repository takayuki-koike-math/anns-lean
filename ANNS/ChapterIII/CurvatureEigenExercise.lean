module

public import ANNS.ChapterIII.ChernLineOperator

/-! # ANNS III.2.109. Mini-Exercise III.2.109 and formula (183) in any diagonal coframe, as in Appendix p.903 -/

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
    [TopologicalSpace (TotalSpace (H 1) V)]

namespace Presentation

variable (P : Presentation A V 1)

open Bidegree Bidegree.WithFrame
open scoped TensorProduct

variable {U T R : Opens X} {p q : ℕ}

open Bidegree.WithFrame.Connection Bidegree.FiberHodge OneOne
open scoped ComplexOrder ComplexConjugate

variable {P} {b : A.Pure n} (g : Fundamental.Metric b)

namespace Hodge

open MeasureTheory HodgeVolume
open scoped InnerProductSpace

variable (h : P.Metric)
set_option backward.defeqAttrib.useBackward true

open Positivity
set_option maxRecDepth 4096

/-- Formula (183). The scalar c may absorb both the coefficient of the
monomial and a non-unit length of the chosen holomorphic line frame. -/
theorem formula_183 (a : P.Inside U) (z : a.val.domain)
    (d : Coframe ((a.val.baseMetric g).m z) (curvatureMatrix h a.val z))
    (J : Index p a.val.dim) (K : Index q a.val.dim)
    {v : Coeff a.val.dim 1} {c : ℂ}
    (hv : back d.B (v 0) = c • monomial J K) :
    let G := (a.val.baseMetric g).m z
    let M := evalM z 1 (h.M a.val)
    fiber G M (fiberA G (thetaValue h a z) v) v =
      ((selected d.γ J + selected d.γ K - ∑ i,d.γ i : ℝ) : ℂ) * fiber G M v v := by
  dsimp only
  rw [monomial_action g h a z d J K hv,fiber_scale]

/-- The normalized diagonal coframe exists at each point and the formula
holds there for every monomial, including the empty holomorphic or
antiholomorphic multi-index. No differentiability of eigenvectors is used. -/
theorem mini_2_109 (a : P.Inside U) (z : a.val.domain) :
    ∃ d : Coframe ((a.val.baseMetric g).m z) (curvatureMatrix h a.val z),
      d.γ = displayEigen g h a.val z ∧ Monotone d.γ ∧
      ∀ {p q : ℕ} (J : Index p a.val.dim) (K : Index q a.val.dim)
        (v : Coeff a.val.dim 1) (c : ℂ), back d.B (v 0) = c • monomial J K →
        let G := (a.val.baseMetric g).m z
        let M := evalM z 1 (h.M a.val)
        fiber G M (fiberA G (thetaValue h a z) v) v =
          ((selected d.γ J + selected d.γ K - ∑ i,d.γ i : ℝ) : ℂ) * fiber G M v v := by
  let hg := (a.val.baseMetric g).pos z z.property
  let hr := curvature_hermitian h a.val z
  refine ⟨increasingFrame hg hr,increasing_values hg hr,?_,?_⟩
  · rw [increasing_values]
    exact eigen_mono hg hr
  intro i j J K v c hv
  exact formula_183 g h a z (increasingFrame hg hr) J K hv

theorem nakano_monomial (a : P.Inside U) (z : a.val.domain)
    (d : Coframe ((a.val.baseMetric g).m z) (curvatureMatrix h a.val z))
    (J : Index p a.val.dim) (K : Index q a.val.dim)
    (v : P.MixedForm U) {c : ℂ}
    (hv : back d.B (values v a z 0) = c • monomial J K) :
    pointPair g h (nakano g h U v) v a z =
      ((selected d.γ J + selected d.γ K - ∑ i,d.γ i : ℝ) : ℂ) * pointPair g h v v a z := by
  rw [pointPair,pointPair,nakano_values]
  exact formula_183 g h a z d J K hv

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
