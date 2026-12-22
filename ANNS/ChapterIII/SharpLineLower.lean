module

public import ANNS.ChapterIII.CurvatureSum
public import ANNS.ChapterIII.CurvatureLowerBound
public import ANNS.ChapterIII.InverseNakano
public import ANNS.ChapterIII.PositiveLine
public import ANNS.ChapterIII.WeightCover

/-! # ANNS III.2.109. The sharp endpoint bound on all (n,q) coefficients and positive definiteness -/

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

theorem positive_iff_displays :
    h.IsPositive ↔ ∀ a, h.PositiveCurvature a := by
  constructor
  · intro hp a z hz
    have he := hp a _ (a.from_domain hz)
    rwa [Metric.iCurvature,a.e.right_inv hz.1] at he
  intro hp a x hx
  exact hp a _ (a.to_domain hx)

theorem top_lower (e : q ≤ n) (a : P.Inside ⊤) (z : a.val.domain)
    (v : Coeff a.val.dim 1) (hv : ∀ i, ofType n q (v i)) :
    let G := (a.val.baseMetric g).m z
    let M := evalM z 1 (h.M a.val)
    (gammaSum g h e (a.val.e.symm z) : ℂ) * fiber G M v v ≤
      fiber G M (fiberA G (thetaValue h a z) v) v := by
  have he : a.val.dim = n := dim_target a.val.admitted z.property.1 b
  have hw : ofType a.val.dim q (v 0) := by
    convert hv 0 using 2
  rw [gammaSum_chart]
  exact displayed_lower g h a z (e.trans he.ge) _ hw

theorem top_bounds (e : q ≤ n) : Bounds g h n q (gammaSum g h e) := by
  intro a z v hv
  simpa only [Complex.re_ofReal_mul] using
    (Complex.le_def.mp (top_lower g h e a z v hv)).1

theorem top_positive (e : q ≤ n) (hq : 0 < q) (hp : h.IsPositive) :
    PositiveA g h n q := by
  intro a z v hv hn
  exact lt_of_lt_of_le (mul_pos
    (Complex.pos_iff.mpr ⟨gammaSum_positive g h ((positive_iff_displays h).mp hp) e hq _,rfl⟩)
    (fiber_pos ((a.val.baseMetric g).pos _ z.property) (h.eval_posDef a.val z) hn))
    (top_lower g h e a z v hv)

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
