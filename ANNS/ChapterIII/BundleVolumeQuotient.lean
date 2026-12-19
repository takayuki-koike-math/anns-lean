module

public import ANNS.ChapterIII.MetricBundleLambda

/-! # ANNS III.2.105. Scalar coefficients against dV, compatible on arbitrary overlaps -/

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
open Atlas.Pure

def quotient (A : Mat m) (v : Alg m) : ℂ := density m v / A.det

theorem quotient_invariant {l : ℕ}
    {c : OpenPartialHomeomorph X (H m)} {c' : OpenPartialHomeomorph X (H l)}
    (hc : A.Admits ⟨m,c⟩) (hd : A.Admits ⟨l,c'⟩)
    {z : H m} (hz : z ∈ c.target) (ht : c.symm z ∈ c'.source) (v : Alg l) :
    quotient (baseEntries g c z) (back (Jacobian.hol (c' ∘ c.symm) z) v) =
      quotient (baseEntries g c' (c' (c.symm z))) v := by
  have e₁ := dim_target hc hz b
  have e₂ := dim_target hd (c'.map_source ht) b
  subst m
  subst l
  have he : z ∈ (between c c').source := ⟨hz,ht⟩
  have hn : (Complex.normSq (Jacobian.hol (between c c') z).det : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr
      (by rw [Complex.normSq_eq_norm_sq]; exact pow_ne_zero _ (norm_ne_zero_iff.mpr
        ((Atlas.Pure.transition hc hd).det_ne he)))
  rw [baseEntries_eq,baseEntries_eq,b.matrix_change g.val hc hd he,quotient,quotient,
    NormalCoordinates.pullMetric,det_pull,density_back]
  exact mul_div_mul_left _ _ hn

def localDensity (g : Fundamental.Metric b) (α : P.BaseForm U) (a : P.Inside U)
    (z : H a.val.dim) : ℂ :=
  quotient ((a.val.baseMetric g).m z) (Bidegree.evaluate a.val.domain z (α.val a))

theorem density_change (α : P.BaseForm U) (a c : P.Inside U) (e : a.val.base ≤ c.val.base)
    {z : H a.val.dim} (hz : z ∈ a.val.domain) :
    localDensity g α a z = localDensity g α c (a.val.coords c.val z) := by
  obtain ⟨a,ha⟩ := a
  obtain ⟨c,hc⟩ := c
  let f := a.substitution c e
  have hp (w : Local c.domain) : Bidegree.evaluate a.domain z
      (Bidegree.WithFrame.Connection.pull f w) =
      back (Jacobian.hol (a.coords c) z) (Bidegree.evaluate c.domain (a.coords c z) w) :=
    f.pullForm_apply w hz
  rw [localDensity,localDensity,α.change a c ha hc e,hp]
  exact quotient_invariant g a.admitted c.admitted hz.1 (c.source (e (a.from_domain hz))) _

theorem pair_quotient (h : P.Metric) (v w : P.MixedForm U) (a : P.Inside U)
    (z : a.val.domain) :
    localDensity g (h.pair (starE g P U v) w) a z = pointPair g h v w a z := by
  rw [localDensity,quotient,pair_density,mul_div_cancel_left₀ _
    ((a.val.baseMetric g).pos z z.property).det_pos.ne']

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
