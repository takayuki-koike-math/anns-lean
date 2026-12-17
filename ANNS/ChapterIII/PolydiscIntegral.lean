module

public import ANNS.ChapterIII.CoordinatePartial

/-! # ANNS III.1, p.363. Iterated Cauchy formula including all multi-indices -/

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

def closedBox (c : H n) (R : Fin n → ℝ) : Set (H n) := {z | ∀ i, z i ∈ closedBall (c i) (R i)}
def openBox (c : H n) (R : Fin n → ℝ) : Set (H n) := {z | ∀ i, z i ∈ ball (c i) (R i)}

theorem slot_box (hz : z ∈ closedBox c R) {i : Fin n} {w : ℂ}
    (hw : w ∈ closedBall (c i) (R i)) : slot z i w ∈ closedBox c R := by
  intro j
  by_cases h : j = i
  · subst j;simpa only [slot_apply] using hw
  · rw [slot_ne _ h]
    exact hz j

theorem slice_closed (hf : AnalyticOnNhd ℂ f (closedBox c R)) (hz : z ∈ closedBox c R)
    (i : Fin n) : DifferentiableOn ℂ (f ∘ slot z i) (closedBall (c i) (R i)) := by
  intro w hw
  exact ((hf _ (slot_box hz hw)).differentiableAt.comp w
    (slot_deriv _ _ _).differentiableAt).differentiableWithinAt

/-- Each integration variable runs once around its positively oriented boundary circle. -/
def nested (f : H n → ℂ) (c : H n) (R : Fin n → ℝ) (a : Fin n → ℕ) :
    List (Fin n) → H n → ℂ
  | [], z => f z
  | j :: l, z => (2 * (Real.pi:ℂ) * I / (a j).factorial)⁻¹ *
    ∮ w in C(c j,R j), (1 / (w - z j)^(a j+1)) • nested f c R a l (slot z j w)

theorem nested_eq (hf : AnalyticOnNhd ℂ f (closedBox c R)) (a : Fin n → ℕ)
    {l : List (Fin n)} (h : l.Nodup) (hz : z ∈ closedBox c R)
    (hi : ∀ i ∈ l, z i ∈ ball (c i) (R i)) :
    nested f c R a l z = mixedD a l f z := by
  induction l generalizing z with
  | nil => rfl
  | cons i l ih =>
    obtain ⟨hn,hl⟩ := List.nodup_cons.mp h
    have hm : AnalyticOnNhd ℂ (mixedD a l f) (closedBox c R) :=
      fun y hy ↦ mixedD_analytic (hf _ hy) _ _
    have ht := hi i List.mem_cons_self
    have hr : 0 < R i := (dist_nonneg (x := z i) (y := c i)).trans_lt ht
    have hs := (slice_closed hm hz i).circleIntegral_one_div_sub_pow_smul (a i) ht
    have hd : AnalyticAt ℂ (mixedD a l f) (slot z i (z i)) := by
      rw [slot_self];exact hm z hz
    rw [iterated_slot hd,slot_self] at hs
    have ne : (2 * (Real.pi:ℂ) * I / (a i).factorial) ≠ 0 :=
      div_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr
        Real.pi_ne_zero)) I_ne_zero) (by exact_mod_cast (Nat.factorial_ne_zero (a i)))
    rw [nested,mixedD,← inv_mul_cancel_left₀ ne (((coordD i)^[a i] (mixedD a l f)) z)]
    congr 1
    rw [← smul_eq_mul,← hs]
    apply circleIntegral.integral_congr hr.le
    intro w hw
    have hw' := slot_box hz (sphere_subset_closedBall hw)
    have e := ih hl hw' (by
      intro j hj
      rw [slot_ne _ (show j ≠ i by rintro rfl;exact hn hj)]
      exact hi j (List.mem_cons_of_mem i hj))
    simp only [e,Function.comp_apply]

theorem cauchy_derivatives (hf : AnalyticOnNhd ℂ f (closedBox c R))
    (hz : z ∈ openBox c R) (a : Fin n → ℕ) :
    multiD a f z = nested f c R a (List.finRange n) z :=
  (nested_eq hf a (List.nodup_finRange n) (fun i ↦ ball_subset_closedBall (hz i))
    (fun i _ ↦ hz i)).symm

theorem cauchy_formula (hf : AnalyticOnNhd ℂ f (closedBox c R)) (hz : z ∈ openBox c R) :
    f z = nested f c R 0 (List.finRange n) z := by
  have he (l : List (Fin n)) : mixedD 0 l f = f := by
    induction l with
    | nil => rfl
    | cons i l h => simp [mixedD,h]
  simpa only [multiD,he] using cauchy_derivatives hf hz 0

end ANNS.ChapterIII.Polydisc
