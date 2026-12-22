module

public import ANNS.ChapterIII.TestExtension
public import ANNS.ChapterIII.TestScalarAction
public import ANNS.ChapterIII.L2SectionUnique

/-! # ANNS III.2.107. Continuous scalar multiplication on the Hilbert completion -/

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


variable {f : X → ℂ}

theorem embed_square (v : Tests P p q) :
    Integrable (fun x ↦ ‖atFibre g h p q x v‖ ^ 2) (dV g) ∧
      (∫ x, ‖atFibre g h p q x v‖ ^ 2 ∂dV g) = ‖embed g h p q v‖ ^ 2 :=
  Represents.square g h (represents_test g h v)

theorem scalarTest_bound (hf : P.SmoothOn ⊤ f) {C : ℝ} (hn : 0 ≤ C)
    (hb : ∀ x, ‖f x‖ ≤ C) (v : Tests P p q) :
    ‖embed g h p q (scalarTest hf p q v)‖ ≤ C * ‖embed g h p q v‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  obtain ⟨hi,he⟩ := embed_square g h v
  obtain ⟨hj,hd⟩ := embed_square g h (scalarTest hf p q v)
  rw [mul_pow,← he,← hd,← integral_const_mul]
  refine integral_mono hj (hi.const_mul _) fun x ↦ ?_
  rw [scalarTest_point,norm_smul,mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hb _) 2) (sq_nonneg _)

/-- A compactly supported smooth complex scalar, independent of auxiliary metrics. -/
structure Multiplier (P : Presentation A V r) where
  val : X → ℂ
  smooth : P.SmoothOn ⊤ val
  compact : HasCompactSupport val

omit [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X] [T2Space X] in
theorem scalar_continuous (hf : P.SmoothOn ⊤ f) : Continuous f := by
  apply continuous_iff_continuousAt.mpr
  intro y
  obtain ⟨a,ha⟩ := inside P (U := ⊤) (show y ∈ (⊤ : Opens X) from trivial)
  have hs := (hf a).continuousOn.continuousAt
    (a.val.domain.isOpen.mem_nhds (a.val.to_domain ha))
  refine (hs.comp (a.val.e.continuousAt (a.val.source ha))).congr_of_eventuallyEq ?_
  filter_upwards [a.val.e.open_source.mem_nhds (a.val.source ha)] with t ht
  simp only [Function.comp_apply,a.val.e.left_inv ht]

theorem scalarMap_exists (φ : Multiplier P) (p q : ℕ) :
    ∃ L : L2Forms g h p q →L[ℂ] L2Forms g h p q, ∀ v,
      L (embed g h p q v) = embed g h p q (scalarTest φ.smooth p q v) := by
  obtain ⟨C,hC⟩ := φ.compact.exists_bound_of_continuous (scalar_continuous φ.smooth)
  refine extends_tests g h ((embed g h p q).comp (scalarTest φ.smooth p q))
    ⟨max C 0,?_⟩
  exact scalarTest_bound g h φ.smooth (le_max_right _ _) (fun x ↦ (hC x).trans (le_max_left _ _))

def scalarMap (φ : Multiplier P) (p q : ℕ) := (scalarMap_exists g h φ p q).choose

theorem scalarMap_apply (φ : Multiplier P) (v : Tests P p q) :
    scalarMap g h φ p q (embed g h p q v) = embed g h p q (scalarTest φ.smooth p q v) :=
  (scalarMap_exists g h φ p q).choose_spec v

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
