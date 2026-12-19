module

public import ANNS.ChapterIII.L2FibreNorm

/-! # ANNS III.2.107–108. Smooth approximants with summable increments -/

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

theorem fast_sequence (u : L2Forms g h p q) :
    ∃ a : ℕ → Tests P p q, Tendsto (fun i ↦ embed g h p q (a i)) atTop (𝓝 u) ∧
      Summable (fun i ↦ ‖embed g h p q (a (i+1)-a i)‖) := by
  choose a ha using fun i : ℕ ↦ (embed_dense g h p q).exists_dist_lt u
    (show 0 < (1/2 : ℝ) ^ i by positivity)
  have hb : Summable (fun i ↦ dist u (embed g h p q (a i))) :=
    Summable.of_nonneg_of_le (fun _ ↦ dist_nonneg) (fun i ↦ (ha i).le) summable_geometric_two
  refine ⟨a,tendsto_iff_dist_tendsto_zero.mpr ?_,?_⟩
  · simp_rw [dist_comm _ u]
    exact hb.tendsto_atTop_zero
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun i ↦ ?_)
    (((summable_nat_add_iff 1).mpr hb).add hb)
  rw [_root_.map_sub (embed g h p q) (a (i+1)) (a i),← dist_eq_norm]
  exact dist_triangle_left _ _ _

theorem sum_norm_majorant {a : ℕ → Tests P p q}
    (ha : Summable (fun i ↦ ‖embed g h p q (a i)‖)) :
    ∃ B : Lp ℝ 2 (dV g), ∀ᵐ x ∂dV g,
      HasSum (fun i ↦ ‖atFibre g h p q x (a i)‖) (B x) := by
  let F := fun i ↦ size g h (a i)
  have hs : Summable (fun i ↦ ‖F i‖) := by simpa only [F,size_norm] using ha
  refine ⟨∑' i,F i,?_⟩
  filter_upwards [Lp.hasSum_coeFn_tsum (tsum_eNorm_ne_top_iff_summable_norm.mpr hs),
    ae_all_iff.mpr (fun i ↦ size_ae g h (a i))] with x hx he
  simpa only [F,he] using hx

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
