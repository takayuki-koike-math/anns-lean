module

public import ANNS.ChapterI.SmoothLocalInverse
public import Mathlib.Geometry.Manifold.SmoothEmbedding
public import Mathlib.Topology.MetricSpace.HausdorffDimension

/-! # I.8.66 — avoiding the bad secants and tangent vectors by Hausdorff dimension
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Topology Bundle TopologicalSpace MeasureTheory
open scoped ContDiff Manifold

namespace ANNS.GreeneWu
open Module

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [AddCommGroup H] [Module ℝ H] {k : ℕ} {K : Set E} {T : E → H →ₗ[ℝ] ℝ}

/-- A single column of the projection can be chosen in any prescribed open set. -/
theorem dense_column (hk : finrank ℝ E < k)
    (ht : ∀ f,DifferentiableOn ℝ (fun x ↦ T x f) K)
    (g : Fin k → H) {h : H} (hh : ∀ x ∈ K,T x h ≠ 0) :
    Dense {b : Fin k → ℝ | ∀ x ∈ K,∃ i,T x (g i + b i • h) ≠ 0} := by
  let A : E → Fin k → ℝ := fun x i ↦ -(T x (g i)) / T x h
  have hd : DifferentiableOn ℝ A K :=
    differentiableOn_pi.mpr fun i ↦ by
      simp only [A,div_eq_mul_inv]
      exact (ht (g i)).neg.mul ((ht h).inv hh)
  have hlt : dimH (A '' K) < finrank ℝ (Fin k → ℝ) := by
    refine (hd.dimH_image_le.trans (dimH_mono (subset_univ K))).trans_lt ?_
    rw [Real.dimH_univ_eq_finrank,finrank_pi,Fintype.card_fin]
    exact_mod_cast hk
  refine (dense_compl_of_dimH_lt_finrank hlt).mono ?_
  intro b hb x hx
  by_contra! he
  apply hb
  refine ⟨x,hx,funext fun i ↦ (div_eq_iff (hh x hx)).mpr ?_⟩
  have h₀ := he i
  rw [map_add,map_smul,smul_eq_mul] at h₀
  exact (eq_neg_of_add_eq_zero_left (by rw [add_comm]; exact h₀)).symm

end ANNS.GreeneWu
