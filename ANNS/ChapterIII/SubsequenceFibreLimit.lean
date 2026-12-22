module

public import ANNS.ChapterIII.CompleteKahlerWeight

/-! # ANNS III.2.107. Almost-everywhere graph convergence of a subsequence in the true pointwise norm -/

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


variable {u : L2Forms g h p q} {f : (x : X) → Fibre g h p q x}

def distSize (hf : Represents g h u f) : Lp ℝ 2 (dV g) :=
  (Represents.mem g h hf).toLp _

theorem distSize_norm (hf : Represents g h u f) : ‖distSize g h hf‖ = ‖u‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [← (Represents.square g h hf).2,← real_inner_self_eq_norm_sq,L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [(Represents.mem g h hf).coeFn_toLp] with x hx
  rw [distSize,hx,real_inner_self_eq_norm_sq,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)]

theorem subsequence_ae {a : ℕ → Tests P p q}
    (ha : Tendsto (fun i ↦ embed g h p q (a i)) atTop (𝓝 u)) (hf : Represents g h u f) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∀ᵐ x ∂dV g,
      Tendsto (fun i ↦ atFibre g h p q x (a (σ i))) atTop (𝓝 (f x)) := by
  let H (i : ℕ) := Represents.sub g h (represents_test g h (a i)) hf
  let B := fun i ↦ distSize g h (H i)
  have ht : Tendsto B atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simpa only [B,distSize_norm,norm_zero] using (tendsto_sub_nhds_zero_iff.mpr ha).norm
  obtain ⟨σ,hσ,hs⟩ := (tendstoInMeasure_of_tendsto_Lp ht).exists_seq_tendsto_ae
  refine ⟨σ,hσ,?_⟩
  filter_upwards [hs,ae_all_iff.mpr (fun i ↦ (Represents.mem g h (H i)).coeFn_toLp),
    (Lp.coeFn_zero ℝ 2 (dV g))] with x hx he hz
  rw [hz,Pi.zero_apply] at hx
  rw [tendsto_iff_dist_tendsto_zero]
  simp only [B,distSize,he] at hx
  simpa only [dist_eq_norm] using hx

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
