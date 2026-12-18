module

public import ANNS.ChapterIII.OrderUnits

/-! # ANNS III.2.62. Division by a coordinate via the Oka analytic divided difference -/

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

open Hardy
open scoped Weierstrass

variable {P Q : FormalMultilinearSeries ℂ (W ι) ℂ} {f g : W ι → ℂ} {j : ι}

def param (j : ι) (v : W ι) := v j

theorem param_analytic (j : ι) : AnalyticAt ℂ (param j) 0 :=
  (EuclideanSpace.proj j : W ι →L[ℂ] ℂ).analyticAt _

def axis (j : ι) : HolGerm (W ι) := ofFun (param j) (param_analytic j)

def reset (j : ι) (v : W ι) := v - param j v • vector j

theorem reset_zero (j : ι) : reset j 0 = 0 := by simp [reset,param]

theorem reset_analytic (j : ι) : AnalyticAt ℂ (reset j) 0 :=
  analyticAt_id.sub ((param_analytic j).smul analyticAt_const)

theorem reset_apply (j : ι) (v : W ι) : reset j v j = 0 := by
  simp [reset,param,vector]

theorem axis_divides {f : W ι → ℂ} (hf : AnalyticAt ℂ f 0) :
    axis j ∣ ofFun f hf ↔ ∀ᶠ v in 𝓝 (0 : W ι), v j = 0 → f v = 0 := by
  constructor
  · rintro ⟨u,he⟩
    have h : f =ᶠ[𝓝 0] param j * u.representative := by
      apply Germ.coe_eq.mp
      rw [Germ.coe_mul,representative_germ]
      exact congrArg Subtype.val he
    exact h.mono fun v hv h0 ↦ by rw [hv,Pi.mul_apply,param,h0,zero_mul]
  intro h
  let g (v : W ι) := Oka.Cartan.slopeAt (vector j) f (reset j v) (param j v)
  have hg : AnalyticAt ℂ g 0 := by
    have ht := Oka.Cartan.slope_hol (e := vector j) hf 0 (by simpa)
    exact ht.comp_of_eq ((reset_analytic j).prod (param_analytic j)) (by simp [reset_zero,param])
  refine ⟨ofFun g hg,Subtype.ext (Germ.coe_eq.mpr ?_)⟩
  have hc : Tendsto (reset j) (𝓝 (0 : W ι)) (𝓝 0) := by
    simpa only [reset_zero] using (reset_analytic j).continuousAt.tendsto
  filter_upwards [hc.eventually h] with v hv
  change f v = param j v * g v
  have hh := hv (reset_apply j v)
  have he : reset j v + param j v • vector j = v := sub_add_cancel _ _
  by_cases hz : param j v = 0
  · rw [hz,zero_smul,add_zero] at he
    rw [hz,zero_mul,← he];exact hh
  unfold g
  rw [Oka.Cartan.slope_value _ hz,he,hh,sub_zero,mul_div_cancel₀ _ hz]

end ANNS.ChapterIII.VanishingOrder
