module

public import ANNS.ChapterIII.HardyProjectionBound

/-! # ANNS III.1.24. Taylor projection and division as bounded linear maps -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000

namespace ANNS.ChapterIII.Hardy

open Filter Set Metric
open scoped Topology NNReal Classical
open Oka.Preparation
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {K U : Set E} {r ρ : ℝ} {f g : E × W Unit → ℂ}

open UniformSpace
variable [CompactSpace ↥K] {hr : 0 < r}

variable [FiniteDimensional ℂ E]

def projRaw (n : ℕ) (a : A K Unit hr) :=
  ofAnalytic hr (partialSum_regular hr.le (representative_regular a) n)

def tailRaw (n : ℕ) (a : A K Unit hr) :=
  ofAnalytic hr (tail_regular hr.le (representative_regular a) n)

theorem projRaw_eval (n : ℕ) (a : A K Unit hr) {p : E × W Unit} (hp : p ∈ K ×ˢ ball 0 r) :
    ev K Unit hr p (projRaw n a) = ∑ k ∈ Finset.range n,
      coefficient r (fun _ ↦ k) (a.val ⟨p.1,hp.1⟩) * (line.symm p.2)^k := by
  rw [projRaw,ev_ofAnalytic _ _ hp,partialSum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have e := congrArg (fun b : A K Unit hr ↦ b.val ⟨p.1,hp.1⟩) (ofAnalytic_representative a)
  exact congrArg (fun c : ℂ ↦ c * (line.symm p.2)^k)
    ((taylor_trace hr (representative_regular a) k ⟨p.1,hp.1⟩).trans (congrArg _ e))

theorem raw_bounds (n : ℕ) (a : A K Unit hr) :
    ‖projRaw n a‖ ≤ ‖a‖ ∧ ‖tailRaw n a‖ ≤ (r^n)⁻¹ * ‖a‖ := by
  have h := projection_bounds hr n (representative_regular a)
  rw [ofAnalytic_representative] at h
  exact h

def projLinear (n : ℕ) : A K Unit hr →ₗ[ℂ] A K Unit hr where
  toFun := projRaw n
  map_add' := by
    intro a b
    refine ev_ext fun p hp ↦ ?_
    rw [map_add,projRaw_eval _ _ hp,projRaw_eval _ _ hp,projRaw_eval _ _ hp]
    simp only [Submodule.coe_add,ContinuousMap.add_apply,map_add,add_mul,Finset.sum_add_distrib]
  map_smul' := by
    intro c a
    refine ev_ext fun p hp ↦ ?_
    rw [map_smul,projRaw_eval _ _ hp,projRaw_eval _ _ hp]
    simp only [Submodule.coe_smul_of_tower,ContinuousMap.smul_apply,map_smul,RingHom.id_apply,
      smul_eq_mul,Finset.mul_sum,mul_assoc]

theorem M_tailRaw (n : ℕ) (a : A K Unit hr) :
    M E K hr n (tailRaw n a) = a - projLinear n a := by
  have h := analytic_decomposition hr n (representative_regular a)
  rw [ofAnalytic_representative] at h
  exact eq_sub_of_add_eq' h.symm

def tailLinear (n : ℕ) : A K Unit hr →ₗ[ℂ] A K Unit hr where
  toFun := tailRaw n
  map_add' := by
    intro a b
    apply injective_M n
    rw [map_add,M_tailRaw,M_tailRaw,M_tailRaw,map_add,add_sub_add_comm]
  map_smul' := by
    intro c a
    apply injective_M n
    rw [map_smul,M_tailRaw,M_tailRaw,map_smul,RingHom.id_apply,smul_sub]

def P (n : ℕ) : A K Unit hr →L[ℂ] A K Unit hr :=
  (projLinear n).mkContinuous 1 (fun a ↦ by rw [one_mul];exact (raw_bounds n a).1)

def Q (n : ℕ) : A K Unit hr →L[ℂ] A K Unit hr :=
  (tailLinear n).mkContinuous (r^n)⁻¹ (fun a ↦ (raw_bounds n a).2)

theorem decomposition_A (n : ℕ) (a : A K Unit hr) :
    a = P n a + M E K hr n (Q n a) :=
  (eq_sub_iff_add_eq'.mp (M_tailRaw n a)).symm

end ANNS.ChapterIII.Hardy
