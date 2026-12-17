module

public import ANNS.ChapterIII.CoordinateCommute

/-! # ANNS III.1, pp.362–363. Agreement of holomorphic and Wirtinger multi-indices -/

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

def dz (i : Fin n) (f : H n → ℂ) (x : H n) := Wirtinger.D f x (e i)

def mixedZ (a : Fin n → ℕ) : List (Fin n) → (H n → ℂ) → H n → ℂ
  | [], f => f
  | i :: l, f => (dz i)^[a i] (mixedZ a l f)

def partialZ (a : Fin n → ℕ) (f : H n → ℂ) := mixedZ a (List.finRange n) f

theorem dz_eq (hf : AnalyticAt ℂ f x) (he : g =ᶠ[𝓝 x] f) (i : Fin n) :
    dz i g =ᶠ[𝓝 x] coordD i f := by
  filter_upwards [he.fderiv (𝕜 := ℝ),hf.eventually_analyticAt] with y h hy
  rw [dz,coordD,← D_holomorphic hy.differentiableAt,Wirtinger.D,h]
  rfl

theorem dz_iterate (hf : AnalyticAt ℂ f x) (he : g =ᶠ[𝓝 x] f) (i : Fin n) (k : ℕ) :
    (dz i)^[k] g =ᶠ[𝓝 x] (coordD i)^[k] f := by
  induction k with
  | zero => exact he
  | succ k ih =>
    simp only [Function.iterate_succ_apply']
    exact dz_eq (iterate_analytic hf i k) ih i

theorem mixedZ_eq (hf : AnalyticAt ℂ f x) (a : Fin n → ℕ) (l : List (Fin n)) :
    mixedZ a l f =ᶠ[𝓝 x] mixedD a l f := by
  induction l with
  | nil => rfl
  | cons i l h => exact dz_iterate (mixedD_analytic hf a l) h i (a i)

theorem partial_eq (hf : AnalyticAt ℂ f x) (a : Fin n → ℕ) :
    partialZ a f x = multiD a f x := (mixedZ_eq hf a (List.finRange n)).eq_of_nhds

end ANNS.ChapterIII.Polydisc
