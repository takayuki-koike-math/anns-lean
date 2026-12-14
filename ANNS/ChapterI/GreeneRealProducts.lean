module

public import ANNS.ChapterI.GreeneRealJets

/-! # Leibniz identity, powers and the carré du champ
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

namespace Divergence
variable {P : Divergence n}

theorem Good.flux_product (h : P.Good U) (ho : IsOpen U) (hf : ContDiffOn ℝ ∞ f U)
    (hg : ContDiffOn ℝ ∞ g U) (hx : x ∈ U) :
    -(P.ρ x)⁻¹ * (∑ i,∑ j,rd i (fun y ↦ f y * P.flux g i j y) x) =
      f x * P.delta g x - P.energy f g x := by
  rw [Divergence.delta,Divergence.energy]
  simp only [Finset.mul_sum,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [rd_mul ho hf (h.flux ho hg i j) i hx]
  have he : P.flux g i j x = P.ρ x * P.a x i j * rd j g x := rfl
  rw [he]
  have hn := (h.positive x hx).ne'
  field_simp
  ring

theorem Good.delta_mul (h : P.Good U) (ho : IsOpen U) (hf : ContDiffOn ℝ ∞ f U)
    (hg : ContDiffOn ℝ ∞ g U) (hx : x ∈ U) :
    P.delta (fun y ↦ f y * g y) x =
      f x * P.delta g x + g x * P.delta f x - 2 * P.energy f g x := by
  have H (i j : Fin n) :
      rd i (P.flux (fun y ↦ f y * g y) i j) x =
        rd i (fun y ↦ f y * P.flux g i j y) x + rd i (fun y ↦ g y * P.flux f i j y) x := by
    refine Eq.trans ?_ (rd_add ho (hf.mul (h.flux ho hg i j))
      (hg.mul (h.flux ho hf i j)) i hx)
    apply Filter.EventuallyEq.eq_of_nhds
    apply rd_congr
    filter_upwards [ho.mem_nhds hx] with y hy
    simp only [Divergence.flux,rd_mul ho hf hg j hy]
    ring
  rw [Divergence.delta]
  simp only [H,Finset.sum_add_distrib,mul_add,h.flux_product ho hf hg hx,
    h.flux_product ho hg hf hx,h.energy_symm hx g f]
  ring

theorem Good.delta_sq (h : P.Good U) (ho : IsOpen U) (hf : ContDiffOn ℝ ∞ f U)
    (hx : x ∈ U) :
    P.delta (fun y ↦ f y ^ 2) x =
      2 * f x * P.delta f x - 2 * P.energy f f x := by
  simp only [sq,h.delta_mul ho hf hf hx]
  ring

theorem energy_pow (P : Divergence n) (ho : IsOpen U) (hf : ContDiffOn ℝ ∞ f U)
    (g : Chart n → ℝ) (hx : x ∈ U) (k : ℕ) :
    P.energy (fun y ↦ f y ^ (k+1)) g x =
      ((k+1:ℕ):ℝ) * f x ^ k * P.energy f g x := by
  simp only [energy,rd_pow ho hf k _ hx,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

theorem Good.delta_pow (h : P.Good U) (ho : IsOpen U) (hf : ContDiffOn ℝ ∞ f U)
    (hx : x ∈ U) (k : ℕ) :
    P.delta (fun y ↦ f y ^ (k+2)) x =
      ((k:ℝ)+2) * f x ^ (k+1) * P.delta f x -
        ((k:ℝ)+2) * ((k:ℝ)+1) * f x ^ k * P.energy f f x := by
  induction k with
  | zero => simpa using h.delta_sq ho hf hx
  | succ k ih =>
    simp only [pow_succ (f _) (k+2)]
    rw [h.delta_mul ho (hf.pow (k+2)) hf hx,ih,P.energy_pow ho hf f hx (k+1)]
    push_cast
    ring

end Divergence

end ANNS.GreeneWu
