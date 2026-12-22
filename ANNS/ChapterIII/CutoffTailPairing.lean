module

public import ANNS.ChapterIII.CutoffWeights
public import ANNS.ChapterIII.CutoffDerivativeBounds
public import ANNS.ChapterIII.CostWithError

/-! # ANNS III.2.113. Mass outside a compact region and localization of the error -/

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

variable (k l : P.Metric)
set_option maxRecDepth 4096

variable [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X] [T2Space X]
open L2Existence
open scoped LinearPMap

open DisplayProbe DisplayProbe.ChernPart

variable (E : Exhaustion g P) (i : ℕ)

theorem defect_cut (w : X → ℝ) (v : Tests P p q) :
    defect g h w (embed g h p q (cutTest g E i v)) =
      defect g h (localized (E.terms i) w) (embed g h p q v) := by
  rw [defect_test,defect_test]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [cutTest,scalarTest_point,norm_smul,Complex.norm_real,Real.norm_eq_abs,mul_pow,
    sq_abs,localized]
  ring

theorem cutoff_tail {m : X → ℝ} {u : L2Forms g h p q}
    (hm : Integrable m (dV g)) (hn : ∀ x,0 ≤ m x)
    (hu : ∀ᵐ x ∂dV g,‖sectionOf g h u x‖ ^ 2 ≤ m x) (v : Tests P p q) :
    ‖⟪u,embed g h p q v⟫_ℂ - ⟪u,embed g h p q (cutTest g E i v)⟫_ℂ‖ ^ 2 ≤
      tailMass g E m i * ‖embed g h p q v‖ ^ 2 := by
  obtain ⟨hi,he⟩ := Represents.pair g h (sectionOf_rep g h u) (represents_test g h v)
  obtain ⟨hj,hf⟩ := Represents.pair g h (sectionOf_rep g h u)
    (represents_test g h (cutTest g E i v))
  obtain ⟨hk,hz⟩ := embed_square g h v
  rw [← he,← hf,← integral_sub hi hj,← hz]
  refine weighted_cauchy (hi.sub hj) ((tail_bound g E i).integrable hm hn) hk
    (fun x ↦ mul_nonneg ((tail_bound g E i).nonneg x) (hn x)) (fun _ ↦ sq_nonneg _) ?_
  filter_upwards [hu] with x hx
  rw [cutTest,scalarTest_point,inner_smul_right,← one_sub_mul,norm_mul,mul_pow,
    ← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,sq_abs,
    tailWeight,mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm _ _) 2).trans ?_
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right hx (sq_nonneg _)

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
