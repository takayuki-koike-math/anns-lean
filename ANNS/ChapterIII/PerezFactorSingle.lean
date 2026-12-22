module

public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-! # ANNS v1.2, III.3.27. Remove the whole zero at a chosen point while preserving the orders elsewhere -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5400
set_option maxHeartbeats 1600000

open Set Filter Function Metric
open scoped Topology Classical
namespace ANNS.ChapterIII.Dynamics.Perez.Periodic

open scoped ENat

variable {F : ℂ → ℂ} {x : ℂ} {n : ℕ}

/-- An honest equality everywhere, with analytic continuation at the zero. -/
theorem remove_zero (ha : AnalyticAt ℂ F x) (hn : analyticOrderAt F x = n) :
    ∃ g : ℂ → ℂ, (∀ z, F z = (z-x)^n * g z) ∧ g x ≠ 0 ∧ AnalyticAt ℂ g x ∧
      ∀ y, y ≠ x → AnalyticAt ℂ F y →
        AnalyticAt ℂ g y ∧ analyticOrderAt g y = analyticOrderAt F y := by
  obtain ⟨v,hv,hv0,he⟩ := ha.analyticOrderAt_eq_natCast.mp hn
  let g (z : ℂ) := if z = x then v z else F z / (z-x)^n
  have ge : g =ᶠ[𝓝 x] v := by
    filter_upwards [he] with z hz
    by_cases e : z = x
    · exact ite_eq_left e
    unfold g
    rw [ite_eq_right e,hz,smul_eq_mul,mul_div_cancel_left₀ _ (pow_ne_zero _ (sub_ne_zero.mpr e))]
  have fe (z : ℂ) : F z = (z-x)^n * g z := by
    by_cases e : z = x
    · subst z
      rw [ge.eq_of_nhds]
      exact he.self_of_nhds
    unfold g
    rw [ite_eq_right e,mul_div_cancel₀ _ (pow_ne_zero _ (sub_ne_zero.mpr e))]
  refine ⟨g,fe,ge.eq_of_nhds.symm ▸ hv0,hv.congr ge.symm,fun y hne hy ↦ ?_⟩
  have gz : g =ᶠ[𝓝 y] fun z ↦ F z / (z-x)^n := by
    filter_upwards [eventually_ne_nhds hne] with z hz
    exact ite_eq_right hz
  have hp : AnalyticAt ℂ (fun z ↦ (z-x)^n) y :=
    (analyticAt_id.sub analyticAt_const).pow _
  have nz := pow_ne_zero n (sub_ne_zero.mpr hne)
  have hg : AnalyticAt ℂ g y := (hy.div hp nz).congr gz.symm
  have eq : analyticOrderAt F y =
      analyticOrderAt (fun z ↦ (z-x)^n * g z) y := analyticOrderAt_congr (Eventually.of_forall fe)
  have e₀ : analyticOrderAt (fun z ↦ (z-x)^n) y = 0 :=
    analyticOrderAt_eq_zero.mpr (Or.inr nz)
  rw [analyticOrderAt_fun_mul hp hg,e₀,zero_add] at eq
  exact ⟨hg,eq.symm⟩

end ANNS.ChapterIII.Dynamics.Perez.Periodic
