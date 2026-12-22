module

public import ANNS.ChapterIII.FibreEvaluation

/-! # ANNS III.2.107–108. The square of the intrinsic fibre norm is integrable on tests -/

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


open Finset
variable {u v : L2Forms g h p q} {f w : (x : X) → Fibre g h p q x}

theorem atFibre_mem (v : Tests P p q) :
    MemLp (fun x ↦ ‖atFibre g h p q x v‖) 2 (dV g) := by
  have hc : Continuous (fun x ↦ ‖atFibre g h p q x v‖) := by
    have ee (x) : ‖atFibre g h p q x v‖ = Real.sqrt (point g h v.val v.val x).re := by
      rw [← atFibre_norm_sq,Real.sqrt_sq (norm_nonneg _)]
    simp_rw [ee]
    exact (Complex.continuous_re.comp (point_continuous g h v.val v.val)).sqrt
  apply (memLp_two_iff_integrable_sq hc.aestronglyMeasurable).mpr
  simp only [atFibre_norm_sq]
  exact (point_integrable g h (Or.inr (test_compact v))).re

def size (v : Tests P p q) : Lp ℝ 2 (dV g) := (atFibre_mem g h v).toLp _

theorem size_ae (v : Tests P p q) :
    ∀ᵐ x ∂dV g, size g h v x = ‖atFibre g h p q x v‖ :=
  (atFibre_mem g h v).coeFn_toLp

theorem size_norm (v : Tests P p q) : ‖size g h v‖ = ‖embed g h p q v‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [← embed_integral,← real_inner_self_eq_norm_sq,L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [size_ae g h v] with x hx
  rw [hx,real_inner_self_eq_norm_sq,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _),atFibre_norm_sq]

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
