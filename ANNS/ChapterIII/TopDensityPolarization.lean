module

public import ANNS.ChapterIII.TopDegreeNormDensity
public import ANNS.ChapterIII.IntegralMetricChange

/-! # ANNS III.2.112. Polarization of the top-degree density and invariance of the weighted pairing on each measurable set -/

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

set_option maxRecDepth 4096
variable (g' : Fundamental.Metric b)

theorem scaled_pair {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] (T : E →ₗ[ℂ] F)
    (r : ℝ) (ht : ∀ v,r * ‖T v‖ ^ 2 = ‖v‖ ^ 2) (v w : E) :
    (r : ℂ) * ⟪T v,T w⟫_ℂ = ⟪v,w⟫_ℂ := by
  have he (x : E) : (r : ℂ) * (‖T x‖ : ℂ) ^ 2 = (‖x‖ : ℂ) ^ 2 := by
    rw [← Complex.ofReal_pow,← Complex.ofReal_mul,ht,Complex.ofReal_pow]
  simp only [inner_eq_sum_norm_sq_div_four,← map_smul,← map_sub,← map_add,
    ← mul_div_assoc,mul_add,mul_sub,← mul_assoc,RCLike.ofReal_eq_complex_ofReal,he]

theorem top_pair (x : X) (v w : Fibre g h n 0 x) :
    (ratio g g' x : ℂ) * ⟪changeFibre g h g' n 0 x v,changeFibre g h g' n 0 x w⟫_ℂ =
      ⟪v,w⟫_ℂ :=
  scaled_pair _ _ (formula_185_eq g h g' x) v w

variable [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X]

theorem setIntegral_change {S : Set X} (hs : MeasurableSet S)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : X → E) :
    ∫ x in S,f x ∂dV g' = ∫ x in S,(ratio g g' x) • f x ∂dV g := by
  rw [← integral_indicator hs,integral_change g g',← integral_indicator hs]
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : x ∈ S <;> simp [hx]

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
