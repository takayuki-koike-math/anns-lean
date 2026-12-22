module

public import ANNS.ChapterIII.NadelTopMass
public import ANNS.ChapterIII.NadelWeightedSolution

/-! # ANNS III.2.134. The canonical coefficient in a possibly different bounded reference volume -/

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

variable (P) (U : Opens X)

variable {P U}
open MeasureTheory HodgeVolume
variable {K : Set X}

variable (h : P.Metric)

open scoped InnerProductSpace
variable [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X] [T2Space X]


set_option backward.defeqAttrib.useBackward true
open GraphCore L2Existence
open scoped LinearPMap

open DisplayProbe
set_option maxRecDepth 4096

open scoped ENNReal
set_option maxHeartbeats 2100000

open LocalDolbeault WithLp DisplayProbe.ChernPart


open WeightedIntegral _root_.ANNS.ChapterIII.ComplexGeometry.Multiplier
variable (a : P.Inside ⊤) (s : P.SingularMetric) (G : Fundamental.Metric b)

def detIn (y : X) : ℝ := (baseEntries g a.val.e (a.val.e y)).det.re

omit [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X] [T2Space X] in
theorem ratio_detIn {y : X} (hy : y ∈ a.val.base) :
    ratio G g y * detIn G a y = detIn g a y := by
  have hs := a.val.source hy
  have he := ratio_chart G g a.val.admitted (a.val.e.map_source hs)
  rw [a.val.e.left_inv hs] at he
  exact (Complex.re_ofReal_mul _ _).symm.trans (congrArg Complex.re he)

omit [T2Space X] in
theorem readCanonical_finite {C : ℝ} (hu : ∀ y,y ∈ a.val.base)
    (hc : ∀ y,detIn G a y ≤ C) {ψ : X → EReal}
    (hψ : ∀ᵐ y ∂dV G, ψ y = (s.weight a.val y : EReal))
    {f : ∀ y,Fibre g h a.val.dim 0 y} (hf : Integrable (fieldMass g h s f) (dV g)) :
    FiniteMass (dV G) ψ (readCanonical g h a f) := by
  have hi := (integrable_change G g).mp hf
  have hz : ∀ y,0 ≤ ratio G g y * fieldMass g h s f y :=
    fun y ↦ mul_nonneg (ratio_pos G g y).le
      (mul_nonneg (bundleWeight_pos h s y).le (sq_nonneg _))
  have h1 := (hasFiniteIntegral_iff_ofReal (ae_of_all (dV G) hz)).mp hi.2
  apply finite_domination (C := max C 0) h1
  filter_upwards [hψ] with y hy
  rw [WeightedIntegral.density,hy,← EReal.coe_neg,EReal.exp_coe,
    ← ENNReal.ofReal_mul (sq_nonneg _),← ENNReal.ofReal_mul (le_max_right C 0),
    ← readCanonical_mass g h a s f (hu y)]
  apply ENNReal.ofReal_le_ofReal
  change detIn g a y * _ ≤ _
  rw [← ratio_detIn g a G (hu y),mul_comm (ratio G g y),mul_assoc]
  exact mul_le_mul_of_nonneg_right ((hc y).trans (le_max_left _ _)) (hz y)

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry