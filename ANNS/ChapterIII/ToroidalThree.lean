module

public import ANNS.ChapterIII.ToroidalSteps

/-! # ANNS III.2.202. Compatibility equations on three generators and the residual cyclic equation -/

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

variable {P Q : E} {H b : E → ℂ}

def rem (Q : E) (b H : E → ℂ) (x : E) := b x - (H (x+Q) - H x)

theorem Compatible.remainder (e : Compatible P Q f b) (h : ∀ x,H (x+P) - H x = f x) :
    Function.Periodic (rem Q b H) P := by
  intro x
  unfold rem
  have i := e x
  rw [← h,← h,add_right_comm x Q] at i
  linear_combination -i

theorem per_of_periodic (h₁ : Function.Periodic b p₁) (h₂ : Function.Periodic b p₂)
    (x : E) (k : Index) : b (x + per k) = b x := by
  rw [per_coordinates,← add_assoc,h₂.zsmul,h₁.zsmul]

theorem solve_three (A : Windows a) (d : Bound (phase θ))
    (hf : Holomorphic f) (hg : Holomorphic g) (hb : Holomorphic b)
    (e : Compatible p₁ p₂ f g)
    (i : Compatible p₁ (generator a θ) f b) (j : Compatible p₂ (generator a θ) g b) :
    ∃ (K : E → ℂ) (c : ℂ),Holomorphic K ∧
      (∀ x,K (x+p₁) - K x = f x) ∧ (∀ x,K (x+p₂) - K x = g x) ∧
      ∀ x,K (x+generator a θ) - K x = b x - c := by
  obtain ⟨H,hH,h₁,h₂⟩ := solve_two hf hg e
  have hol : Holomorphic (rem (generator a θ) b H) :=
    hb.sub ((hH.translated _).sub hH)
  obtain ⟨F,hF,h⟩ := descends hol (per_of_periodic (i.remainder h₁) (j.remainder h₂))
  obtain ⟨G,c,hG,e⟩ := solvable A (phase_norm θ) d F hF
  let K (x : E) := H x + G (expPair x)
  have he (x : E) (k : Index) : K (x+per k)-K x = H (x+per k)-H x := by
    unfold K
    rw [exp_per,add_sub_add_right_eq_sub]
  refine ⟨K,c,fun x => (hH x).add ((hG _ (exp_mem x)).comp (exp_analytic x)),
    fun x => (he x (1,0)).trans (h₁ x),fun x => (he x (0,1)).trans (h₂ x),fun x => ?_⟩
  have t := e _ (exp_mem x)
  rw [h,rem,← exp_gen A θ] at t
  unfold K
  linear_combination -t

end ANNS.ChapterIII.Kazama.Toroidal
