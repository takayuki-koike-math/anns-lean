module

public import ANNS.ChapterIII.CoordinatePartial
public import Oka.Bounded

/-! # ANNS III.1, p.363. Local uniform convergence of all holomorphic partials via Oka -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 570000

namespace ANNS.ChapterIII.Polydisc

open Complex
open scoped ComplexConjugate Classical

open Matrix ComplexTangent
open scoped Matrix ComplexOrder

open OneOne Wirtinger Asymptotics Filter Set Metric
open scoped Topology ContDiff

variable {n : ℕ} {f g : H n → ℂ} {x : H n}

variable {c z : H n} {R : Fin n → ℝ} {D : Set (H n)} {a : Fin n → ℕ}

variable {u : ℕ → H n → ℂ}

theorem iterate_limit (hD : IsOpen D) (hf : ∀ j, AnalyticOnNhd ℂ (u j) D)
    (hlim : TendstoLocallyUniformlyOn u f atTop D) (i : Fin n) (k : ℕ) :
    TendstoLocallyUniformlyOn (fun j ↦ (coordD i)^[k] (u j)) ((coordD i)^[k] f) atTop D := by
  induction k with
  | zero => exact hlim
  | succ k ih =>
    have hd (j : ℕ) : DifferentiableOn ℂ ((coordD i)^[k] (u j)) D :=
      fun y hy ↦ (iterate_analytic (hf j _ hy) i k).differentiableAt.differentiableWithinAt
    have h := Oka.Preparation.holomorphic_locally_uniform_limit_fderiv hD hd ih
    simp only [Function.iterate_succ_apply']
    exact (ContinuousLinearMap.apply ℂ ℂ (e i)).uniformContinuous.comp_tendstoLocallyUniformlyOn h.2

theorem mixed_limit (hD : IsOpen D) (hf : ∀ j, AnalyticOnNhd ℂ (u j) D)
    (hlim : TendstoLocallyUniformlyOn u f atTop D) (a : Fin n → ℕ) (l : List (Fin n)) :
    TendstoLocallyUniformlyOn (fun j ↦ mixedD a l (u j)) (mixedD a l f) atTop D := by
  induction l with
  | nil => exact hlim
  | cons i l ih =>
    exact iterate_limit hD (fun j y hy ↦ mixedD_analytic (hf j y hy) a l) ih i (a i)

/-- One limit function serves simultaneously for all indices, including order zero. -/
theorem weierstrass (hD : IsOpen D) (hf : ∀ j, DifferentiableOn ℂ (u j) D)
    (hlim : TendstoLocallyUniformlyOn u f atTop D) :
    AnalyticOnNhd ℂ f D ∧ ∀ a, TendstoLocallyUniformlyOn
      (fun j ↦ multiD a (u j)) (multiD a f) atTop D := by
  refine ⟨Oka.Cauchy.analyticOnNhd_of_differentiableOn hD
      (Oka.Preparation.holomorphic_locally_uniform_limit_fderiv hD hf hlim).1, ?_⟩
  exact fun a ↦ mixed_limit hD
    (fun j ↦ Oka.Cauchy.analyticOnNhd_of_differentiableOn hD (hf j)) hlim a (List.finRange n)

end ANNS.ChapterIII.Polydisc
