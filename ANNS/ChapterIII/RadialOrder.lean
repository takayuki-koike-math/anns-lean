module

public import Oka.CutHadamard
public import Mathlib.Analysis.Analytic.Order

/-! # ANNS III.2.61. One-variable order on every line through the centre of a germ -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

namespace ANNS.ChapterIII.VanishingOrder

open Oka (HolGerm)
open Oka.HolGerm Oka.Grauert.Cut Filter Set
open scoped Topology Classical ENat

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {ι : Type} [Fintype ι] {n m k : ℕ} {a b : HolGerm E}

def ray (v : E) (z : ℂ) := z • v

theorem ray_analytic (v : E) : AnalyticAt ℂ (ray v) (0 : ℂ) :=
  analyticAt_id.smul analyticAt_const

theorem ray_zero (v : E) : ray v 0 = 0 := zero_smul ℂ v

def radial (a : HolGerm E) (v : E) := analyticOrderAt (a.representative ∘ ray v) 0

theorem analytic_radial (a : HolGerm E) (v : E) :
    AnalyticAt ℂ (a.representative ∘ ray v) 0 :=
  (show AnalyticAt ℂ a.representative (ray v 0) by rw [ray_zero]; exact a.representative_analytic).comp
    (ray_analytic v)

theorem radial_of {f : E → ℂ} (e : a.val = (f : Germ (𝓝 (0 : E)) ℂ)) (v : E) :
    radial a v = analyticOrderAt (f ∘ ray v) 0 := by
  have he : a.representative =ᶠ[𝓝 (0 : E)] f := Germ.coe_eq.mp (a.representative_germ.trans e)
  apply analyticOrderAt_congr
  have ht : Tendsto (ray v) (𝓝 (0 : ℂ)) (𝓝 0) := by
    simpa only [ray_zero] using (ray_analytic v).continuousAt.tendsto
  exact he.comp_tendsto ht

theorem radial_fun {f : E → ℂ} (hf : AnalyticAt ℂ f 0) (v : E) :
    radial (ofFun f hf) v = analyticOrderAt (f ∘ ray v) 0 :=
  radial_of (f := f) rfl v

theorem radial_mul (a b : HolGerm E) (v : E) :
    radial (a * b) v = radial a v + radial b v := by
  rw [radial_of (f := a.representative * b.representative) (by
    change a.val * b.val = _
    rw [← a.representative_germ,← b.representative_germ]; rfl)]
  exact analyticOrderAt_mul (analytic_radial a v) (analytic_radial b v)

theorem radial_add (a b : HolGerm E) (v : E) :
    min (radial a v) (radial b v) ≤ radial (a + b) v := by
  rw [radial_of (a := a + b) (f := a.representative + b.representative) (by
    change a.val + b.val = _
    rw [← a.representative_germ,← b.representative_germ]; rfl)]
  exact le_analyticOrderAt_add (f := a.representative ∘ ray v) (g := b.representative ∘ ray v) (z₀ := 0)

theorem radial_sub (a b : HolGerm E) (v : E) :
    min (radial a v) (radial b v) ≤ radial (a - b) v := by
  rw [radial_of (a := a - b) (f := a.representative - b.representative) (by
    change a.val - b.val = _
    rw [← a.representative_germ,← b.representative_germ]; rfl)]
  exact le_analyticOrderAt_sub (f := a.representative ∘ ray v) (g := b.representative ∘ ray v) (z₀ := 0)

theorem radial_pos (ha : a ∈ maximal E) (v : E) : 1 ≤ radial a v := by
  have e : a.representative 0 = value a := congrArg Germ.value a.representative_germ
  apply Order.one_le_iff_pos.mpr
  apply pos_iff_ne_zero.mpr
  exact analyticOrderAt_ne_zero.mpr ⟨analytic_radial a v,by rw [Function.comp_apply,ray_zero,e]; exact ha⟩

theorem radial_le (ha : a ∈ maximal E ^ k) (v : E) : (k : ℕ∞) ≤ radial a v := by
  induction k generalizing a with
  | zero => simp
  | succ k ih =>
    rw [pow_succ] at ha
    refine Submodule.mul_induction_on ha ?_ ?_
    · intro x hx y hy
      rw [radial_mul,Nat.cast_succ]
      exact add_le_add (ih hx) (radial_pos hy v)
    intro x y hx hy
    exact (le_min hx hy).trans (radial_add x y v)

end ANNS.ChapterIII.VanishingOrder
