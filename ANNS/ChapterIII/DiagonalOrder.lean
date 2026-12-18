module

public import ANNS.ChapterIII.RadialCriterion
public import Mathlib.Analysis.Analytic.IteratedFDeriv

/-! # ANNS III.2.61. Taylor series on lines detect membership in every power -/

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

variable {f : E → ℂ} {P : FormalMultilinearSeries ℂ E ℂ}

theorem ray_derivative (hP : HasFPowerSeriesAt f P 0) (v : E) (k : ℕ) :
    iteratedDeriv k (f ∘ ray v) 0 =
      (k.factorial : ℂ) * P k (fun _ ↦ v) := by
  let u : ℂ →L[ℂ] E := (1 : ℂ →L[ℂ] ℂ).smulRight v
  have h : HasFPowerSeriesAt (f ∘ u) (P.compContinuousLinearMap u) 0 :=
    (show HasFPowerSeriesAt f P (u 0) by rw [map_zero];exact hP).compContinuousLinearMap
  obtain ⟨r,hh⟩ := h
  change iteratedDeriv k (f ∘ u) 0 = _
  rw [iteratedDeriv_eq_iteratedFDeriv,hh.iteratedFDeriv_eq_sum_of_completeSpace]
  simp [FormalMultilinearSeries.compContinuousLinearMap,u,Finset.sum_const,nsmul_eq_mul,
    Fintype.card_perm]

theorem radial_series (hP : HasFPowerSeriesAt f P 0) (v : E) :
    (k : ℕ∞) ≤ radial (ofFun f hP.analyticAt) v ↔ ∀ j < k, P j (fun _ ↦ v) = 0 := by
  have hf : AnalyticAt ℂ (f ∘ ray v) 0 :=
    (show AnalyticAt ℂ f (ray v 0) by rw [ray_zero];exact hP.analyticAt).comp (ray_analytic v)
  rw [radial_fun,natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hf]
  simp [ray_derivative hP,Nat.factorial_ne_zero]

theorem mem_iff_series [FiniteDimensional ℂ E] (hP : HasFPowerSeriesAt f P 0) :
    ofFun f hP.analyticAt ∈ maximal E ^ k ↔ ∀ j < k, ∀ v : E, P j (fun _ ↦ v) = 0 := by
  simp only [mem_iff_radial,radial_series hP]
  exact ⟨fun h j hj v ↦ h v j hj,fun h v j hj ↦ h j hj v⟩

end ANNS.ChapterIII.VanishingOrder
