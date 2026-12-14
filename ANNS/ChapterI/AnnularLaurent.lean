module

public import ANNS.ChapterI.AnnulusSplitting
public import Mathlib.Analysis.Complex.TaylorSeries

/-! # I.9.1. Laurent expansion with unconditional summation over the integers -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
open Set Function TopologicalSpace Filter Topology

open Metric Complex
namespace ANNS.AnnularCauchy

variable {r R a : ℝ} {f : ℂ → ℂ} {z : ℂ}

theorem inv_mem_disc (hr : 0<r) (hz : r<‖z‖) : z⁻¹ ∈ ball (0 : ℂ) r⁻¹ := by
  rw [mem_ball,dist_zero_right,norm_inv]
  exact (inv_lt_inv₀ (hr.trans hz) hr).mpr hz

theorem inv_mem_exterior (hr : 0<r) (hz : z ∈ ball (0 : ℂ) r⁻¹) (hn : z ≠ 0) : r<‖z⁻¹‖ := by
  rw [mem_ball,dist_zero_right] at hz
  rw [norm_inv]
  exact (lt_inv_comm₀ hr (norm_pos_iff.mpr hn)).mpr hz

theorem circle_pieces (ha : 0<a) (hf : ContinuousOn f (sphere 0 a)) :
    DifferentiableOn ℂ (cauchy f a) (ball 0 a) ∧
    DifferentiableOn ℂ (exterior f a) (ball 0 a⁻¹) ∧ exterior f a 0=0 := by
  refine ⟨fun z hz ↦ ?_,exterior_differentiable ha hf,exterior_zero _ _⟩
  rw [mem_ball,dist_zero_right] at hz
  exact (cauchy_differentiable ha.le hf hz.ne).differentiableWithinAt

def taylorCoeff (f : ℂ → ℂ) (n : ℕ) := (n.factorial : ℂ)⁻¹ * iteratedDeriv n f 0

theorem taylor_sum (hf : DifferentiableOn ℂ f (ball 0 R)) (hz : z ∈ ball (0 : ℂ) R) :
    HasSum (fun n : ℕ ↦ taylorCoeff f n * z ^ n) (f z) := by
  refine (Complex.hasSum_taylorSeries_on_ball hf hz).congr_fun ?_
  intro n
  simp only [taylorCoeff,sub_zero,smul_eq_mul]
  ring

def indices : ℕ ⊕ ℕ ≃ ℤ where
  toFun := Sum.elim Int.ofNat Int.negSucc
  invFun
    | .ofNat n => .inl n
    | .negSucc n => .inr n
  left_inv := by rintro (a|b) <;> rfl
  right_inv := by rintro (a|b) <;> rfl

def coeff (r R : ℝ) (f : ℂ → ℂ) : ℤ → ℂ
  | .ofNat n => taylorCoeff (inner r R f) n
  | .negSucc n => taylorCoeff (outer r R f) (n+1)

theorem laurent (hr : 0<r) (h : r<R) (hf : DifferentiableOn ℂ f (annulus r R))
    (hz : z ∈ annulus r R) : HasSum (fun k : ℤ ↦ coeff r R f k * z ^ k) (f z) := by
  have hi := taylor_sum (inner_holomorphic hr h hf) (show z ∈ ball (0 : ℂ) R by
    rw [mem_ball,dist_zero_right];exact hz.2)
  have ho := taylor_sum (outer_holomorphic hr h hf) (inv_mem_disc hr hz.1)
  have ht := (hasSum_nat_add_iff' 1).mpr ho
  have hc : taylorCoeff (outer r R f) 0=0 := by simp [taylorCoeff,outer_zero]
  simp only [Finset.sum_range_one,hc,zero_mul,sub_zero] at ht
  rw [← split hr h hf hz,← indices.hasSum_iff]
  apply HasSum.sum
  · refine hi.congr_fun fun n ↦ ?_
    symm
    change _ = taylorCoeff (inner r R f) n * z ^ (n:ℤ)
    simp
  · refine ht.congr_fun fun n ↦ ?_
    symm
    change _ = taylorCoeff (outer r R f) (n+1) * z ^ (Int.negSucc n)
    simp [zpow_negSucc]

end ANNS.AnnularCauchy
