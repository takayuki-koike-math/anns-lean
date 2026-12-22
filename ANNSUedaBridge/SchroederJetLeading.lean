module

public import ANNSUedaBridge.SchroederJetAnalytic

/-! # ANNS IV.8.11. Leading differences under analytic substitution -/

@[expose] public section
noncomputable section
open Set Function Filter Asymptotics
open scoped Topology Classical
open ANNS.ChapterIII.Dynamics.Schroeder
namespace ANNS.ChapterIV.Conjugacy

set_option maxHeartbeats 1050000
set_option Elab.async false

variable {n m : ℕ} {f g h : ℂ → ℂ} {a b : ℂ}

theorem Order.same (hf : Order n f) (e : f =ᶠ[𝓝 0] g) : Order n g :=
  IsBigO.congr' hf e EventuallyEq.rfl

theorem Order.add (hf : Order n f) (hg : Order n g) :
    Order n (fun z => f z + g z) := IsBigO.add hf hg

theorem Order.mul (hf : Order n f) (hg : Order m g) :
    Order (n+m) (fun z => f z * g z) :=
  (IsBigO.mul hf hg).congr_right (fun _ => (pow_add _ _ _).symm)

theorem Order.scale (hf : Order n f) (a : ℂ) :
    Order n (fun z => a * f z) := IsBigO.const_mul_left hf a

theorem Order.power (hf : Order 1 f) (n : ℕ) :
    Order n (fun z => f z ^ n) := by
  apply (IsBigO.pow hf n).congr_right
  intro z
  rw [pow_one]

theorem power_order (n : ℕ) : Order n (fun z => z ^ n) := isBigO_refl _ _

theorem first_order (hh : AnalyticAt ℂ h 0) (hz : h 0 = 0) : Order 1 h := by
  apply (order_iff (has_series hh)).mpr
  intro i hi
  rw [show i = 0 by omega]
  exact (exponent (has_series hh)).1.trans hz

theorem linear_part (hh : AnalyticAt ℂ h 0) (hz : h 0 = 0) :
    Order 2 (fun z => h z - deriv h 0 * z) := by
  have t := leading (has_series hh) ((order_iff (has_series hh)).mp (first_order hh hz))
  simpa only [(exponent (has_series hh)).2, pow_one] using t

theorem power_linear_part (hh : AnalyticAt ℂ h 0) (hz : h 0 = 0) (n : ℕ) :
    Order (n+1) (fun z => h z ^ n - (deriv h 0 * z) ^ n) := by
  induction n with
  | zero =>
    simpa only [pow_zero, sub_self] using
      (show Order 1 (fun _ => (0 : ℂ)) from isBigO_zero _ _)
  | succ n ih =>
    have d : Order 1 (fun z => deriv h 0 * z) := by
      simpa only [pow_one] using (power_order 1).scale (deriv h 0)
    have x := ((first_order hh hz).power n).mul (linear_part hh hz)
    have y := ih.mul d
    apply (x.add y).same
    filter_upwards with z
    simp only [pow_succ]
    ring

/-- f-g = a w^n + O(w^(n+1)). -/
def Leading (f g : ℂ → ℂ) (n : ℕ) (a : ℂ) : Prop :=
  Order (n+1) (fun z => f z - g z - a*z^n)

theorem Leading.congr (v : Leading f g n a) {F G : ℂ → ℂ}
    (e : f =ᶠ[𝓝 0] F) (d : g =ᶠ[𝓝 0] G) : Leading F G n a := by
  apply Order.same v
  filter_upwards [e,d] with z hz hw
  rw [hz,hw]

theorem Leading.below (v : Leading f g n a) :
    Order n (fun z => f z - g z) := by
  have z := Order.add (Order.lower v) ((power_order n).scale a)
  simpa only [sub_add_cancel] using z

theorem Leading.pre (v : Leading f g n a) (hh : AnalyticAt ℂ h 0) (hz : h 0 = 0) :
    Leading (f ∘ h) (g ∘ h) n (a * deriv h 0 ^ n) := by
  have t : Tendsto h (𝓝 0) (𝓝 0) := by simpa only [hz] using hh.continuousAt.tendsto
  have m : Order (n+1) (fun z => f (h z) - g (h z) - a * h z ^ n) :=
    (IsBigO.comp_tendsto v t).trans ((first_order hh hz).power (n+1))
  apply (m.add ((power_linear_part hh hz n).scale a)).same
  filter_upwards with z
  simp only [comp_apply, mul_pow]
  ring

theorem Leading.pre_one (v : Leading f g n a) (hh : AnalyticAt ℂ h 0)
    (hz : h 0 = 0) (hd : deriv h 0 = 1) :
    Leading (f ∘ h) (g ∘ h) n a := by
  simpa only [hd, one_pow, mul_one] using v.pre hh hz

end ANNS.ChapterIV.Conjugacy
