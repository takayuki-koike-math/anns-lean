module

public import Oka.Noetherian
public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent

/-! # ANNS III.1.26. Regularity in the last variable and the big-O condition -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000

namespace ANNS.ChapterIII.Weierstrass
open Filter Polynomial
open scoped Topology Classical
open Oka (HolGerm germAt)
open Oka.HolGerm
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {N : ℕ} {P Q : Polynomial (HolGerm V)} {f g : HolGerm (V × ℂ)}

open Asymptotics

theorem powers_nonzero (m : ℕ) : ∃ᶠ z in 𝓝 (0 : ℂ), z ^ m ≠ 0 := by
  refine Frequently.filter_mono (f := 𝓝[≠] (0 : ℂ)) ?_ nhdsWithin_le_nhds
  exact (show ∀ᶠ z in 𝓝[≠] (0 : ℂ), z ^ m ≠ 0 from
    (eventually_mem_nhdsWithin (s := {(0 : ℂ)}ᶜ)).mono (fun z hz ↦ pow_ne_zero _ hz)).frequently

theorem powers_unique {m n : ℕ}
    (h : (fun z : ℂ ↦ z ^ m) =Θ[𝓝 0] (fun z ↦ z ^ n)) : m = n := by
  rcases lt_trichotomy m n with hm | hmn | hn
  · exact ((isLittleO_pow_pow hm).not_isBigO (powers_nonzero n) h.isBigO).elim
  · exact hmn
  · exact ((isLittleO_pow_pow hn).not_isBigO (powers_nonzero m) h.isBigO_symm).elim

/-- One-variable form of the expansion in the first part of Definition III.1.26. -/
theorem leading_iff {F : ℂ → ℂ} (hF : AnalyticAt ℂ F 0) (N : ℕ) :
    analyticOrderAt F 0 = N ↔
      ∃ c : ℂ, c ≠ 0 ∧ (fun w ↦ F w - c * w ^ N) =O[𝓝 0] (fun w ↦ w ^ (N+1)) := by
  constructor
  · intro he
    obtain ⟨G,hG,hc,h⟩ := hF.analyticOrderAt_eq_natCast.mp he
    refine ⟨G 0,hc,?_⟩
    have b := hG.differentiableAt.hasDerivAt.isBigO_sub
    apply ((isBigO_refl (fun z : ℂ ↦ z ^ N) (𝓝 0)).mul b).congr'
    · filter_upwards [h] with w hw
      rw [hw,smul_eq_mul,sub_zero,mul_sub,mul_comm _ (G 0)]
    · exact Eventually.of_forall (fun w ↦ by simp only [sub_zero,pow_succ])
  · rintro ⟨c,hc,h⟩
    have he : F ~[𝓝 0] (fun w ↦ c * w ^ N) :=
      IsLittleO.const_mul_right hc (h.trans_isLittleO (isLittleO_pow_pow (Nat.lt_succ_self _)))
    have ht : F =Θ[𝓝 0] (fun w ↦ w ^ N) :=
      he.isTheta.trans ((isTheta_const_mul_left hc).mpr (isTheta_refl _ _))
    have hne : analyticOrderAt F 0 ≠ ⊤ := by
      intro eq
      apply powers_nonzero N
      filter_upwards [analyticOrderAt_eq_top.mp eq,ht.eq_zero_iff] with z hz e
      exact not_not.mpr (e.mp hz)
    rw [← Nat.cast_analyticOrderNatAt hne]
    congr 1
    apply powers_unique
    simpa only [sub_zero] using (hF.isTheta_pow_sub hne).symm.trans ht

def axis (f : HolGerm (V × ℂ)) (w : ℂ) := f.representative (0,w)

theorem axis_analytic (f : HolGerm (V × ℂ)) : AnalyticAt ℂ (axis f) 0 :=
  f.representative_analytic.comp_of_eq (f := fun w : ℂ ↦ ((0 : V),w))
    (analyticAt_const.prod analyticAt_id) rfl

theorem axis_congr {F : V × ℂ → ℂ} (e : (F : Germ (𝓝 (0 : V × ℂ)) ℂ) = f.val) :
    axis f =ᶠ[𝓝 0] fun w ↦ F (0,w) := by
  have h : f.representative =ᶠ[𝓝 0] F := Germ.coe_eq.mp (f.representative_germ.trans e.symm)
  exact h.comp_tendsto (show Tendsto (fun w : ℂ ↦ ((0 : V),w)) (𝓝 0) (𝓝 0) from
    (continuous_const.prodMk continuous_id).continuousAt)

/-- Regular in w of exact order N. -/
def Regular (f : HolGerm (V × ℂ)) (N : ℕ) : Prop := analyticOrderAt (axis f) 0 = N

theorem regular_iff (f : HolGerm (V × ℂ)) (N : ℕ) :
    Regular f N ↔ ∃ c : ℂ, c ≠ 0 ∧
      (fun w ↦ f.representative (0,w) - c * w ^ N) =O[𝓝 0] (fun w ↦ w ^ (N+1)) :=
  leading_iff (axis_analytic f) N

theorem regular_ofFun_iff {F : V × ℂ → ℂ} (hF : AnalyticAt ℂ F 0) (n : ℕ) :
    Regular (ofFun F hF) n ↔ analyticOrderAt (fun w ↦ F (0,w)) 0 = n := by
  rw [Regular,analyticOrderAt_congr (axis_congr (f := ofFun F hF) (F := F) rfl)]

theorem Regular.nonvanishing (h : Regular f N) : ¬ ∀ᶠ w in 𝓝 (0 : ℂ), f.representative (0,w) = 0 :=
  fun e ↦ ENat.top_ne_natCast N ((analyticOrderAt_eq_top.mpr
    (show ∀ᶠ w in 𝓝 (0 : ℂ), axis f w = 0 from e)).symm.trans h)

theorem regular_zero_iff : Regular f 0 ↔ IsUnit f := by
  have he : axis f 0 = value f := congrArg Germ.value f.representative_germ
  rw [Regular,Nat.cast_zero,analyticOrderAt_eq_zero,he,isUnit_iff_value_ne_zero]
  simp only [axis_analytic,not_true_eq_false,false_or]

end ANNS.ChapterIII.Weierstrass
