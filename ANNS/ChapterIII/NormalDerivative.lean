module

public import ANNS.ChapterIII.TaylorOrder

/-! # ANNS III.2.62. Radial derivatives of a germ multiplied by a coordinate -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

namespace ANNS.ChapterIII.VanishingOrder

open Oka (HolGerm)
open Oka.HolGerm Oka.Grauert.Cut Filter Set
open scoped Topology Classical ENat

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {ι : Type} [Fintype ι] {n m k : ℕ} {a b : HolGerm E}

open Hardy
open scoped Weierstrass

variable {P Q : FormalMultilinearSeries ℂ (W ι) ℂ} {f g : W ι → ℂ} {j : ι}

theorem deriv_mul_z {h : ℂ → ℂ} (hh : AnalyticAt ℂ h 0) (w : ℂ) (k : ℕ) :
    iteratedDeriv (k+1) (fun z ↦ z * w * h z) 0 =
      ((k+1 : ℕ) : ℂ) * w * iteratedDeriv k h 0 := by
  have hw : AnalyticAt ℂ (fun z : ℂ ↦ z * w) 0 := analyticAt_id.mul analyticAt_const
  rw [iteratedDeriv_fun_mul hw.contDiffAt hh.contDiffAt,
    Finset.sum_eq_single_of_mem 1 (Finset.mem_range.mpr (by omega))]
  · simp
  intro i _ hi
  have he : iteratedDeriv i (fun z : ℂ ↦ z*w) 0 = 0 := by
    change iteratedDeriv i (fun z : ℂ ↦ id z * w) 0 = 0
    rw [iteratedDeriv_mul_const_field (id : ℂ → ℂ) w,iteratedDeriv_id]
    simp [hi]
  rw [he,mul_zero,zero_mul]

theorem shift_diag (hP : HasFPowerSeriesAt f P 0) (hQ : HasFPowerSeriesAt g Q 0)
    (he : ∀ᶠ x in 𝓝 (0 : W ι), f x = x j * g x) (v : W ι) (k : ℕ) :
    P (k+1) (fun _ ↦ v) = v j * Q k (fun _ ↦ v) := by
  have ht : Tendsto (ray v) (𝓝 (0 : ℂ)) (𝓝 0) := by
    simpa only [ray_zero] using (ray_analytic v).continuousAt.tendsto
  have h : f ∘ ray v =ᶠ[𝓝 0] fun z ↦ z * v j * (g ∘ ray v) z :=
    ht.eventually he
  have hd := h.iteratedDeriv_eq (k+1)
  have hg := hQ.analyticAt.comp_of_eq (ray_analytic v) (ray_zero v)
  rw [ray_derivative hP,deriv_mul_z hg,ray_derivative hQ] at hd
  apply mul_left_cancel₀ (show ((k+1).factorial : ℂ) ≠ 0 by exact_mod_cast Nat.factorial_ne_zero _)
  rw [hd,Nat.factorial_succ,Nat.cast_mul]
  ring

end ANNS.ChapterIII.VanishingOrder
