module

public import ANNS.ChapterIII.ToroidalCovering

/-! # ANNS III.2.202. Holomorphic functions and local lifts in logarithmic coordinates -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 250000
set_option maxRecDepth 5800
set_option backward.defeqAttrib.useBackward true

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open Set Filter Function Metric ANNS Topology
open scoped Topology Classical Real
namespace ANNS.ChapterIII.Kazama.Toroidal

open Suspension
open Pluriharmonic.Punctured (τ τ_ne_zero branch branch_analytic branch_exp)

variable {a : ℂ} {θ : ℝ} {x y : E} {f g : E → ℂ}

open Suspension.Punctured ComplexGeometry
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]

theorem analytic_exp_iff (b : E → V) (x : E) :
    AnalyticAt ℂ b (expPair x) ↔ AnalyticAt ℂ (b ∘ expPair) x := by
  refine ⟨fun h => h.comp (exp_analytic x),fun h => ?_⟩
  obtain ⟨k,hk⟩ := exp_eq.mp (local_exp (exp_mem x) (exp_mem x)).symm
  let j (z : E) := logAround (expPair x) z + per k
  have hj : AnalyticAt ℂ j (expPair x) := (log_analytic (exp_mem x)).add analyticAt_const
  have hx : x = j (expPair x) := hk
  have he : AnalyticAt ℂ (b ∘ expPair) (j (expPair x)) := hx ▸ h
  apply (he.comp hj).congr
  filter_upwards [(sheet_open starPlane).eventually_mem (exp_mem x)] with z hz
  change b (expPair (logAround (expPair x) z + per k)) = b z
  rw [exp_per,local_exp (exp_mem x) hz]

variable (A : Windows a) (θ : ℝ)

abbrev Space (A : Windows a) (θ : ℝ) := M A (phase_norm θ)
abbrev structureAtlas := model A (phase_norm θ)

theorem good_proj (b : Space A θ → V) (x : E) :
    (structureAtlas A θ).Good b (proj A θ x) ↔ AnalyticAt ℂ (b ∘ proj A θ) x := by
  let g (v : Total A (phase_norm θ)) := if h : v ∈ M A (phase_norm θ) then b ⟨v,h⟩ else 0
  have hv (v : Space A θ) : g v.val = b v := dite_eq_left v.property
  refine (Atlas.good_open (A:=atlas A (phase_norm θ)) (U:=M A (phase_norm θ))
    (p:=proj A θ x) hv).trans ?_
  refine (Suspension.good_iff A (phase_norm θ) g (exp_mem x).1).trans ?_
  rw [analytic_exp_iff]
  exact iff_of_eq (congrArg (fun f : E → V => AnalyticAt ℂ f x) (funext fun z => hv (proj A θ z)))

theorem lift_good {F : Space A θ → E} (h : ∀ᶠ z in 𝓝 x,F (proj A θ z) = z) :
    (structureAtlas A θ).Good F (proj A θ x) :=
  (good_proj A θ F x).mpr (analyticAt_id.congr (h.mono fun _ e => e.symm))

end ANNS.ChapterIII.Kazama.Toroidal
