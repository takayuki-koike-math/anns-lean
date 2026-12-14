module

public import ANNS.ChapterI.GreeneRealGreen

/-! # Real coordinate differentiation and the product rule in first order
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
open EllipticLocal CoordinatePDE

variable {n : ℕ} {U K : Set (Chart n)} {x : Chart n}
    {f g : Chart n → ℝ} {F G : Chart n → ℂ}

theorem rd_add (ho : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) (hg : ContDiffOn ℝ ∞ g U)
    (i : Fin n) (hx : x ∈ U) :
    rd i (fun y ↦ f y + g y) x = rd i f x + rd i g x := by
  change fderiv ℝ (f+g) x _ = _
  rw [fderiv_add ((hf.contDiffAt (ho.mem_nhds hx)).differentiableAt (by simp))
    ((hg.contDiffAt (ho.mem_nhds hx)).differentiableAt (by simp))]
  rfl

theorem rd_const_mul (ho : IsOpen U) (hf : ContDiffOn ℝ ∞ f U)
    (a : ℝ) (i : Fin n) (hx : x ∈ U) :
    rd i (fun y ↦ a * f y) x = a * rd i f x := by
  change fderiv ℝ (a • f) x _ = _
  rw [fderiv_const_smul ((hf.contDiffAt (ho.mem_nhds hx)).differentiableAt (by simp))]
  rfl

theorem rd_mul (ho : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) (hg : ContDiffOn ℝ ∞ g U)
    (i : Fin n) (hx : x ∈ U) :
    rd i (fun y ↦ f y * g y) x = rd i f x * g x + f x * rd i g x := by
  change fderiv ℝ (f*g) x _ = _
  rw [fderiv_mul ((hf.contDiffAt (ho.mem_nhds hx)).differentiableAt (by simp))
    ((hg.contDiffAt (ho.mem_nhds hx)).differentiableAt (by simp))]
  simp only [add_apply,smul_apply,smul_eq_mul,rd]
  ring

theorem rd_pow (ho : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) (k : ℕ)
    (i : Fin n) (hx : x ∈ U) :
    rd i (fun y ↦ f y ^ (k+1)) x = ((k+1:ℕ):ℝ) * f x ^ k * rd i f x := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [pow_succ (f _) (k+1)]
    rw [rd_mul ho (hf.pow (k+1)) hf i hx,ih]
    push_cast
    ring

namespace Divergence
variable {P : Divergence n}

theorem Good.delta_add (h : P.Good U) (ho : IsOpen U) (hf : ContDiffOn ℝ ∞ f U)
    (hg : ContDiffOn ℝ ∞ g U) (hx : x ∈ U) :
    P.delta (fun y ↦ f y + g y) x = P.delta f x + P.delta g x := by
  have H (i j : Fin n) : P.flux (fun y ↦ f y + g y) i j =ᶠ[𝓝 x]
      (fun y ↦ P.flux f i j y + P.flux g i j y) := by
    filter_upwards [ho.mem_nhds hx] with y hy
    simp only [Divergence.flux,rd_add ho hf hg j hy,mul_add]
  unfold Divergence.delta
  rw [← mul_add,← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ (rd_congr (H i j) i).eq_of_nhds.trans
    (rd_add ho (h.flux ho hf i j) (h.flux ho hg i j) i hx)

theorem Good.delta_scale (h : P.Good U) (ho : IsOpen U) (hf : ContDiffOn ℝ ∞ f U)
    (a : ℝ) (hx : x ∈ U) : P.delta (fun y ↦ a * f y) x = a * P.delta f x := by
  have H (i j : Fin n) : P.flux (fun y ↦ a * f y) i j =ᶠ[𝓝 x]
      (fun y ↦ a * P.flux f i j y) := by
    filter_upwards [ho.mem_nhds hx] with y hy
    simp only [Divergence.flux,rd_const_mul ho hf a j hy]
    ring
  unfold Divergence.delta
  rw [mul_left_comm a]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [(rd_congr (H i j) i).eq_of_nhds,rd_const_mul ho (h.flux ho hf i j) a i hx]

end Divergence

end ANNS.GreeneWu
