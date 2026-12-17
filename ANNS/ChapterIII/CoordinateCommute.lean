module

public import ANNS.ChapterIII.CoordinatePartial

/-! # ANNS III.1, pp.362–363. Symmetry of the partials as germs -/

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

theorem coordD_deriv (hf : AnalyticAt ℂ f x) (i j : Fin n) :
    coordD i (coordD j f) x = fderiv ℂ (fderiv ℂ f) x (e i) (e j) := by
  have h := (ContinuousLinearMap.apply ℂ ℂ (e j)).fderiv_comp_left hf.fderiv.differentiableAt
  exact DFunLike.congr_fun h (e i)

theorem coordD_eq (h : f =ᶠ[𝓝 x] g) (i : Fin n) :
    coordD i f =ᶠ[𝓝 x] coordD i g := by
  filter_upwards [h.fderiv (𝕜 := ℂ)] with y hy using DFunLike.congr_fun hy (e i)

theorem iterate_eq (h : f =ᶠ[𝓝 x] g) (i : Fin n) (k : ℕ) :
    (coordD i)^[k] f =ᶠ[𝓝 x] (coordD i)^[k] g := by
  induction k with
  | zero => exact h
  | succ k ih => simpa only [Function.iterate_succ_apply'] using coordD_eq ih i

theorem commute (hf : AnalyticAt ℂ f x) (i j : Fin n) :
    coordD i (coordD j f) =ᶠ[𝓝 x] coordD j (coordD i f) := by
  filter_upwards [hf.eventually_analyticAt] with y hy
  rw [coordD_deriv hy,coordD_deriv hy]
  exact (hy.contDiffAt (n := ∞)).isSymmSndFDerivAt (by simp) _ _

theorem commute_right (hf : AnalyticAt ℂ f x) (i j : Fin n) (k : ℕ) :
    coordD i ((coordD j)^[k] f) =ᶠ[𝓝 x] (coordD j)^[k] (coordD i f) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [Function.iterate_succ_apply']
    exact (commute (iterate_analytic hf j k) _ _).trans (coordD_eq ih j)

theorem commute_power (hf : AnalyticAt ℂ f x) (i j : Fin n) (k m : ℕ) :
    (coordD i)^[k] ((coordD j)^[m] f) =ᶠ[𝓝 x] (coordD j)^[m] ((coordD i)^[k] f) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [Function.iterate_succ_apply']
    exact (coordD_eq ih i).trans (commute_right (iterate_analytic hf i k) _ _ _)

theorem mixed_perm (hf : AnalyticAt ℂ f x) (a : Fin n → ℕ)
    {l m : List (Fin n)} (hp : l.Perm m) :
    mixedD a l f =ᶠ[𝓝 x] mixedD a m f := by
  induction hp with
  | nil => rfl
  | cons i _ ih => exact iterate_eq ih i (a i)
  | swap i j t => exact commute_power (mixedD_analytic hf a t) j i (a j) (a i)
  | trans _ _ h k => exact h.trans k

end ANNS.ChapterIII.Polydisc
