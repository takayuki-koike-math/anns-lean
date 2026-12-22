module

public import ANNSUedaBridge.SchroederJetDiscrepancy

/-! # ANNS IV.8.11. The additive jet kernel on the point-centered space -/

@[expose] public section
noncomputable section
open Set Function Filter Asymptotics
open scoped Topology Classical
open ANNS.ChapterIII.Dynamics.Schroeder
namespace ANNS.ChapterIV.Conjugacy

set_option maxHeartbeats 1050000
set_option Elab.async false

variable {n : ℕ} {a b : ℂ} {h : ℂ → ℂ}

/-- A representative k_b tangent to the identity for n ≥ 2. -/
def shear (n : ℕ) (b z : ℂ) : ℂ := z + b*z^n

theorem shear_analytic (n : ℕ) (b : ℂ) : AnalyticAt ℂ (shear n b) 0 :=
  analyticAt_id.add (analyticAt_const.mul (analyticAt_id.pow n))

theorem shear_zero (hn : 2 ≤ n) (b : ℂ) : shear n b 0 = 0 := by
  simp [shear, zero_pow (by omega : n ≠ 0)]

theorem shear_tangent (hn : 2 ≤ n) (b : ℂ) : deriv (shear n b) 0 = 1 := by
  have d := hasDerivAt_id' (0 : ℂ)
  have e := (d.add ((d.pow n).const_mul b)).deriv
  change deriv ((fun z : ℂ => z) + (fun z : ℂ => b * z^n)) 0 = 1
  simpa [zero_pow (by omega : n - 1 ≠ 0)] using e

theorem shear_invertible (hn : 2 ≤ n) (b : ℂ) : ∃ g, InverseAt (shear n b) g :=
  inverse_at (shear_analytic n b) (shear_zero hn b) (shear_tangent hn b)

theorem shear_leading (n : ℕ) (b : ℂ) : Leading (shear n b) id n b := by
  unfold Leading
  simp only [shear, id_eq, add_sub_cancel_left, sub_self]
  exact isBigO_zero _ _

theorem shear_jet (n : ℕ) (b : ℂ) : Order n (fun z => shear n b z - z) :=
  (shear_leading n b).below

/-- All elements of the projection kernel have a unique scalar parameter. -/
theorem unique_shear (hh : AnalyticAt ℂ h 0)
    (he : Order n (fun z => h z - z)) :
    ∃! b : ℂ, Order (n+1) (fun z => h z - shear n b z) := by
  have hi : AnalyticAt ℂ (id : ℂ → ℂ) 0 := analyticAt_id
  have e := (jet_eq_iff (has_series hh) (has_series hi)).mpr he
  have t (b : ℂ) : Order (n+1) (fun z => h z - shear n b z) ↔
      (series h).coeff n - (series id).coeff n = b := by
    simp only [shear, ← sub_sub]
    change Leading h id n b ↔ _
    rw [leading_iff (has_series hh) (has_series hi), and_iff_right e]
  exact ⟨_,(t _).mpr rfl,fun b hb => ((t b).mp hb).symm⟩

/-- Composition of representatives realizes addition modulo w^(n+1). -/
theorem shear_add (hn : 2 ≤ n) (a b : ℂ) :
    Order (n+1) (fun z => shear n a (shear n b z) - shear n (a+b) z) := by
  have h := (shear_leading n a).pre_one (shear_analytic n b) (shear_zero hn b)
    (shear_tangent hn b)
  apply Order.same h
  filter_upwards with z
  simp only [comp_apply, id_eq, shear]
  ring

theorem shear_act (hh : AnalyticAt ℂ h 0) (hz : h 0 = 0) (ht : deriv h 0 = 1) (b : ℂ) :
    Order (n+1) (fun z => shear n b (h z) - (h z + b*z^n)) := by
  have e := (shear_leading n b).pre_one hh hz ht
  simpa only [Leading, comp_apply, id_eq, sub_sub] using e

theorem shear_action_on_fixed {p : Series} {l : ℂ} {u : Jet n}
    (v : Fixed p l u) (b : ℂ) :
    Order (n+1) (fun z => shear n b (polynomial u z) - corrected u b z) := by
  have t := exponent (polynomial_expansion u)
  exact shear_act (polynomial_expansion u).analyticAt (t.1.symm.trans v.zero)
    (t.2.symm.trans v.one) b

end ANNS.ChapterIV.Conjugacy
