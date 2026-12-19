module

public import ANNS.ChapterIII.CanonicalBundlePairing
public import ANNS.ChapterIII.LineWeight
public import ANNS.ChapterIII.HermitianChartMeasure

/-! # ANNS III.2.(182). The local weight in the line-bundle expression for (182) -/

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

theorem metric_weight_entry (a : P.Display) (z : a.domain) :
    evalM z 1 (h.M a) 0 0 =
      (Real.exp (-h.weight a (a.e.symm z)) : ℂ) := by
  rw [evalM_apply,h.exponential]
  change Complex.exp (-(h.φ a).val z) = _
  rw [h.phi_apply,Complex.ofReal_exp,Complex.ofReal_neg]

theorem formula_182_line (a : P.Display) (z : a.domain) (f : H 1) :
    let G := (a.baseMetric g).m z
    let v := topVector f a.dim
    G.det * fiber G (evalM z 1 (h.M a)) v v =
      ((‖f 0‖^2 * Real.exp (-h.weight a (a.e.symm z)) : ℝ) : ℂ) := by
  dsimp only
  rw [canonical_line ((a.baseMetric g).pos z z.property),metric_weight_entry,Complex.ofReal_mul]

theorem formula_182_line_form {v : P.MixedForm U} (a : P.Inside U) (z : a.val.domain)
    (f : H 1) (hv : values v a z = topVector f a.val.dim) :
    ((a.val.baseMetric g).m z).det * pointPair g h v v a z =
      ((‖f 0‖^2 * Real.exp (-h.weight a.val (a.val.e.symm z)) : ℝ) : ℂ) := by
  rw [pointPair,hv]
  exact formula_182_line g h a.val z f

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
