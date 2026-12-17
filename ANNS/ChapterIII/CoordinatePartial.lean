module

public import ANNS.ChapterIII.LeviPair
public import ANNS.ChapterIII.HartogsSeparate
public import ANNS.ChapterIII.UnitaryNormalForm

/-! # ANNS III.1, p.363. Iterating coordinate derivatives and slicing -/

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

def coordD (j : Fin n) (f : H n → ℂ) (x : H n) := fderiv ℂ f x (e j)

def mixedD (a : Fin n → ℕ) : List (Fin n) → (H n → ℂ) → H n → ℂ
  | [], f => f
  | j :: l, f => ((coordD j)^[a j]) (mixedD a l f)

/-- All coordinates are used, including an empty list in dimension zero. -/
def multiD (a : Fin n → ℕ) (f : H n → ℂ) := mixedD a (List.finRange n) f

def slot (x : H n) (j : Fin n) (w : ℂ) := x + (w - x j) • e j

@[simp] theorem slot_self (x : H n) (j : Fin n) : slot x j (x j) = x := by simp [slot]
@[simp] theorem slot_apply (x : H n) (j : Fin n) (w : ℂ) : slot x j w j = w := by simp [slot,e]
theorem slot_ne (x : H n) {i j : Fin n} (h : i ≠ j) (w : ℂ) :
    slot x j w i = x i := by simp [slot,e,h]

theorem slot_deriv (x : H n) (j : Fin n) (w : ℂ) : HasDerivAt (slot x j) (e j) w := by
  have h := ((((hasDerivAt_id' w).sub_const (x j)).smul_const (e j)).const_add x)
  rw [one_smul] at h
  exact h

theorem coordD_analytic (hf : AnalyticAt ℂ f x) (j : Fin n) :
    AnalyticAt ℂ (coordD j f) x :=
  ((ContinuousLinearMap.apply ℂ ℂ (e j)).analyticAt _).comp hf.fderiv

theorem iterate_analytic (hf : AnalyticAt ℂ f x) (j : Fin n) (k : ℕ) :
    AnalyticAt ℂ ((coordD j)^[k] f) x := by
  induction k with
  | zero => exact hf
  | succ k h => rw [Function.iterate_succ_apply'];exact coordD_analytic h j

theorem mixedD_analytic (hf : AnalyticAt ℂ f x) (a : Fin n → ℕ) (l : List (Fin n)) :
    AnalyticAt ℂ (mixedD a l f) x := by
  induction l with
  | nil => exact hf
  | cons j l h => exact iterate_analytic h _ _

theorem iterated_slot {j : Fin n} {w : ℂ} (hf : AnalyticAt ℂ f (slot x j w)) (k : ℕ) :
    iteratedDeriv k (f ∘ slot x j) w = ((coordD j)^[k] f) (slot x j w) := by
  induction k generalizing w with
  | zero => simp
  | succ k h =>
    have he : iteratedDeriv k (f ∘ slot x j) =ᶠ[𝓝 w] ((coordD j)^[k] f) ∘ slot x j := by
      filter_upwards [(slot_deriv x j w).continuousAt.eventually hf.eventually_analyticAt]
        with z hz using h hz
    rw [iteratedDeriv_succ,he.deriv_eq,Function.iterate_succ_apply']
    exact (((iterate_analytic hf j k).differentiableAt.hasFDerivAt).comp_hasDerivAt w
      (slot_deriv x j w)).deriv

end ANNS.ChapterIII.Polydisc
