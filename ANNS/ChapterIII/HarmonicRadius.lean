module

public import ANNS.ChapterIII.RealLevi

/-! # ANNS III.2.154. The squared radius of a proper map and the differential of an immersion -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1650000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.QConvexity.RealModel

open ANNS.EllipticLocal Set Function Filter Bundle
open ComplexGeometry.AnalyticGeometry.Exhaustion
open scoped Manifold ContDiff Topology
variable {q m : ℕ} {X : Type}

def radius (f : X → Fin q → ℝ) (x : X) : ℝ := ∑ i, (f x i)^2

theorem radius_nonneg (f : X → Fin q → ℝ) (x : X) : 0 ≤ radius f x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem radius_bound {f : X → Fin q → ℝ} {x : X} {c : ℝ} (h : radius f x ≤ c) :
    ‖f x‖ ≤ Real.sqrt c := by
  apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr
  intro i
  have t : (f x i)^2 ≤ radius f x := Finset.single_le_sum (f:=fun j => (f x j)^2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  apply Real.le_sqrt_of_sq_le
  rw [Real.norm_eq_abs,sq_abs]
  exact t.trans h

variable [TopologicalSpace X]

theorem proper_exhausts [T2Space X] {f : X → Fin q → ℝ} (p : IsProperMap f) :
    Exhausts (radius f) := by
  intro c
  have k := p.isCompact_preimage (isCompact_closedBall (0 : Fin q → ℝ) (Real.sqrt c))
  refine k.of_isClosed_subset isClosed_closure (closure_minimal ?_ k.isClosed)
  intro x hx
  rw [mem_preimage,Metric.mem_closedBall,dist_zero_right]
  exact radius_bound (le_of_lt hx)

variable [ChartedSpace (Chart m) X]
    {f : X → Fin q → ℝ}

theorem projected_mfderiv (h : ContMDiff 𝓘(ℝ,Chart m) 𝓘(ℝ,Fin q → ℝ) ∞ f)
    (x : X) (i : Fin q) (v : TangentSpace 𝓘(ℝ,Chart m) x) :
    mfderiv 𝓘(ℝ,Chart m) 𝓘(ℝ) (fun y => f y i) x v =
      (mfderiv 𝓘(ℝ,Chart m) 𝓘(ℝ,Fin q → ℝ) f x v) i := by
  let L : (Fin q → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj i
  have e := mfderiv_comp x (L.differentiableAt.mdifferentiableAt)
    (h.mdifferentiable (by simp) x)
  rw [mfderiv_eq_fderiv,L.fderiv] at e
  exact DFunLike.congr_fun e v

theorem immersion_nonzero (l : 0 < m)
    (h : Manifold.IsSmoothEmbedding 𝓘(ℝ,Chart m) 𝓘(ℝ,Fin q → ℝ) ∞ f) (x : X) :
    ∃ i, mfderiv 𝓘(ℝ,Chart m) 𝓘(ℝ) (fun y => f y i) x ≠ 0 := by
  by_contra! c
  let v : TangentSpace 𝓘(ℝ,Chart m) x := fun _ => (1:ℝ)
  have he : mfderiv 𝓘(ℝ,Chart m) 𝓘(ℝ,Fin q → ℝ) f x v = 0 := by
    change (show Fin q → ℝ from mfderiv 𝓘(ℝ,Chart m) 𝓘(ℝ,Fin q → ℝ) f x v) = 0
    ext i
    rw [← projected_mfderiv h.contMDiff x i v,c i]
    rfl
  have hv := h.isImmersion.mfderiv_injective (by simp) x
    (he.trans (map_zero _).symm)
  exact one_ne_zero (congrFun (show (fun _ : Fin m => (1:ℝ)) = 0 from hv) ⟨0,l⟩)

end ANNS.ChapterIII.QConvexity.RealModel
