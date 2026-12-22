module

public import ANNSUedaBridge.WeldingBoundarySchwarz

/-! # ANNS III.3.11. Removing the normalization in the boundary Schwarz lemma. -/

@[expose] public section
open Set Function TopologicalSpace Filter Metric
open scoped Topology Classical
open ANNS.ChapterIV.Suspension
namespace ANNS.ChapterIII.Dynamics
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1760000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false

namespace Welding
variable {f g h k u v : ℂ → ℂ} {x y z d e μ : ℂ} {r : ℝ} {U V : Set ℂ}

open ANNS.ChapterIII.SmallCycles

open scoped ContDiff
variable {l m n : ℂ → ℂ}

open scoped ComplexConjugate
variable {a b : ℂ}

variable {R δ ε B t : ℝ} {pole : ℝ → ℂ}

variable {P F G : ℂ → ℂ}

variable {s u₀ v₀ : ℝ}
open ANNS.ChapterIII
variable {L : ℂ → ℂ} {N : WithTop ℕ∞}

open Complex (I)
variable {φ ψ : ℝ → ℂ} {n m₁ : ℕ}

theorem flip_circle (ha : a ∈ Uniformization.unit) (hz : z ∈ rim) :
    AnalyticAt ℂ (Uniformization.flip a) z ∧ Uniformization.flip a z ∈ rim := by
  have i : 1 - conj a * z ≠ 0 := by
    apply sub_ne_zero.mpr
    intro e
    have w := congrArg norm e
    rw [norm_one,norm_mul,RCLike.norm_conj,show ‖z‖ = 1 from hz,mul_one] at w
    exact (Uniformization.inside.mp ha).ne w.symm
  have k : ‖a-z‖ = ‖1-conj a*z‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    have t : ‖1-conj a*z‖^2 - ‖a-z‖^2 = (1-‖a‖^2)*(1-‖z‖^2) := by
      simp only [← Complex.normSq_eq_norm_sq,Complex.normSq_sub,map_one,map_mul,
        Complex.normSq_conj,one_mul,Complex.conj_re,Complex.mul_re,Complex.conj_im]
      ring
    rw [show ‖z‖ = 1 from hz,one_pow,sub_self,mul_zero] at t
    exact (sub_eq_zero.mp t).symm
  refine ⟨(analyticAt_const.sub analyticAt_id).div
    (analyticAt_const.sub (analyticAt_const.mul analyticAt_id)) i,?_⟩
  change ‖Uniformization.flip a z‖ = 1
  rw [Uniformization.flip,norm_div,k,div_self (norm_ne_zero_iff.mpr i)]

theorem schwarz_circle (a : DifferentiableOn ℂ P (ball 0 1))
    (j : MapsTo P (ball 0 1) (ball 0 1)) (v : F 1 ∈ rim)
    (e : F =ᶠ[𝓝[ball 0 1] 1] P) : ¬ HasDerivAt F 0 1 := by
  intro h
  have b : P 0 ∈ Uniformization.unit := j (mem_ball_self zero_lt_one)
  have u := flip_circle b v
  refine schwarz_boundary (P:=Uniformization.flip (P 0) ∘ P)
    (F:=Uniformization.flip (P 0) ∘ F)
    ((Uniformization.flip_analytic b).differentiableOn.comp a j)
    (Uniformization.flip_self _) (fun _ hz => Uniformization.flip_mem b (j hz)) u.2 ?_ ?_
  · exact e.fun_comp _
  simpa using u.1.differentiableAt.hasDerivAt.comp (1:ℂ) h

end Welding
end
end ANNS.ChapterIII.Dynamics
