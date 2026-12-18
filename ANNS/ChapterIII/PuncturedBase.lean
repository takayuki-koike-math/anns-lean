module

public import ANNS.ChapterIII.PlaneEquation
public import Mathlib.Analysis.Analytic.IsolatedZeros

/-! # ANNS III.2.43. Isolation of the exceptional value when the base has dimension one -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000

set_option synthInstance.maxHeartbeats 240000
namespace ANNS.ChapterIII.Parametrization
open Filter Set
open scoped Topology Classical
open Oka Oka.Second Oka.FiniteMap Oka.HolGerm Oka.Weak Oka.Third

variable {V B : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup B] [NormedSpace ℂ B]
    {Z T : Set V} {π : V → B} {a : V} {t : V → ℂ}
    {n m k : ℕ} {c : Fin (k+1) → B → ℂ} {d : B → ℂ} {J : B × ℂ → V}

namespace Plane

def axis (z : ℂ) : Space 1 := fun _ ↦ z

theorem axis_apply (x : Space 1) : axis (x 0) = x := by
  funext i
  rw [Subsingleton.elim i 0]
  rfl

theorem isolated {d : Space 1 → ℂ} (ha : AnalyticAt ℂ d 0)
    (hn : ∃ᶠ x in 𝓝 0, d x ≠ 0) (hz : d 0 = 0) :
    ∀ᶠ x in 𝓝 0, d x = 0 ↔ x = 0 := by
  have he : AnalyticAt ℂ axis 0 := 
    (analyticAt_pi_iff (f := fun _ : Fin 1 ↦ (id : ℂ → ℂ))).mpr fun _ ↦ analyticAt_id
  have hc : AnalyticAt ℂ (d ∘ axis) 0 := ha.comp_of_eq he rfl
  have ht : Tendsto (fun x : Space 1 ↦ x 0) (𝓝 0) (𝓝 0) :=
    (continuous_apply 0).continuousAt
  rcases hc.eventually_eq_zero_or_eventually_ne_zero with h | h
  · exfalso
    apply hn
    filter_upwards [ht.eventually h] with x hx hx'
    exact hx' (by simpa only [Function.comp_apply,axis_apply] using hx)
  rw [eventually_nhdsWithin_iff] at h
  filter_upwards [ht.eventually h] with x hx
  refine ⟨fun hd ↦ ?_,fun e ↦ e.symm ▸ hz⟩
  by_contra h'
  have h0 : x 0 ≠ 0 := fun e ↦ h' ((axis_apply x).symm.trans (congrArg axis e))
  exact hx h0 (by rw [Function.comp_apply,axis_apply]; exact hd)

theorem variable_zero :
    (Oka.Grauert.Coordinate.variableAt (0 : Fin 1)).representative 0 = 0 := by
  let u := Oka.Grauert.Coordinate.variableAt (0 : Fin 1)
  change u.representative 0 = 0
  rw [← value_ofFun _ u.representative_analytic,ofFun_rep]
  rfl

end Plane

end ANNS.ChapterIII.Parametrization
