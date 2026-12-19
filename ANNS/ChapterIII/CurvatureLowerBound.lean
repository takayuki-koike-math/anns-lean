module

public import ANNS.ChapterIII.SmoothDolbeaultTests

/-! # ANNS III.2.107. The fibrewise lower bound on A and the integrated estimate on compact tests -/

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

/-- A real lower bound in every fibre, with the actual matrices of the curvature
and both Hermitian metrics. This definition also applies to a variable c. -/
def Bounds (g : Fundamental.Metric b) (h : P.Metric) (p q : ℕ) (c : X → ℝ) : Prop :=
  ∀ (a : P.Inside ⊤) (z : a.val.domain) (w : Coeff a.val.dim r),
    (∀ i, ofType p q (w i)) →
    let A := (a.val.baseMetric g).m z
    let M := evalM z r (h.M a.val)
    c (a.val.e.symm z) * (fiber A M w w).re ≤
      (fiber A M (fiberA A (thetaValue h a z) w) w).re

set_option maxRecDepth 4096 in
theorem bounds_apply {c : X → ℝ} (hc : Bounds g h p q c)
    {v : P.MixedForm ⊤} (hv : P.ofDegree p q v.val) (x : X) :
    c x * (point g h v v x).re ≤ (point g h (nakano g h ⊤ v) v x).re := by
  obtain ⟨a,ha⟩ := inside P (U := ⊤) (show x ∈ (⊤ : Opens X) from trivial)
  let z : a.val.domain := ⟨_,a.val.to_domain ha⟩
  have he := hc a z (values v a z) (fun i ↦ evaluate_type (hv _ a.property i) z.property)
  rw [show a.val.e.symm z = x from a.val.e.left_inv (a.val.source ha)] at he
  rw [point_chart g h _ _ a ha,point_chart g h _ _ a ha,pointPair,pointPair,nakano_values]
  dsimp only at he
  unfold z at he
  exact he

variable [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X] [T2Space X]

theorem weighted_test (hg : g.Kahler) {c : X → ℝ} (hc : Bounds g h p q c) (he : Continuous c)
    (v : Tests P p q) :
    (∫ x,c x * (point g h v.val v.val x).re ∂dV g) ≤
      l2Norm g h (anti P ⊤ v.val) ^ 2 + l2Norm g h (antiDag g h ⊤ v.val) ^ 2 := by
  refine le_trans ?_ (estimate_real g h hg (test_compact v))
  have hi : Integrable (point g h (nakano g h ⊤ v.val) v.val) (dV g) :=
    point_integrable g h (Or.inr (test_compact v))
  refine integral_mono ?_ hi.re (bounds_apply g h hc (test_degree v))
  obtain ⟨K,hk,hv⟩ := test_compact v
  apply (he.mul (Complex.continuous_re.comp (point_continuous g h v.val v.val))).integrable_of_hasCompactSupport
  refine HasCompactSupport.intro hk (fun x hx ↦ ?_)
  have hz : point g h v.val v.val x = 0 :=
    Carried.value_zero g (Supported.pair h (Or.inr hv)) x hx
  change c x * (point g h v.val v.val x).re = 0
  rw [hz,Complex.zero_re,mul_zero]

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
