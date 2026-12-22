module

public import ANNSUedaBridge.ExteriorSymmetry
public import Mathlib.Analysis.Complex.BranchLogRoot
public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
public import Mathlib.Analysis.Complex.CoveringMap
public import Mathlib.Topology.Covering.Basic

/-! # ANNS III.3.11. A holomorphic logarithm on an open simply connected set with a prescribed value. -/

@[expose] public section
open Set Function TopologicalSpace Filter Metric
open scoped Topology Classical
namespace ANNS.ChapterIII.Dynamics
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1760000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false
namespace CircleKAM
open Complex ANNS.AnnularCauchy
open scoped ComplexConjugate
variable {θ r s t u R δ ε : ℝ} {n : ℕ} {z w : ℂ}
variable {K : Set ℂ} {h : OpenPartialHomeomorph ℂ ℂ}
variable {f G H J : ℂ → ℂ} {g k : Circle ≃ₜ Circle} {L V : CircleDeg1Liftˣ}
variable {μ : Circle}

variable {U : Set ℂ}

theorem analytic_log_at (a : IsSimplyConnected U) (b : IsOpen U)
    (p : AnalyticOnNhd ℂ G U) (v : ∀ z ∈ U, G z ≠ 0) (m : z ∈ U) (w : ℂ)
    (e : Complex.exp w = G z) :
    ∃ H, AnalyticOnNhd ℂ H U ∧ H z = w ∧ ∀ x ∈ U, Complex.exp (H x) = G x := by
  obtain ⟨F,t,j⟩ := Complex.exists_continuousOn_eqOn_exp_comp a b p.continuousOn
    (by rintro ⟨x,hx,l⟩;exact v x hx l)
  change ∀ ⦃x⦄, x ∈ U → Complex.exp (F x) = G x at j
  have reg : DifferentiableOn ℂ F U := by
    intro y hy
    have d := Complex.hasStrictDerivAt_exp (F y)
    have i := (d.to_localInverse (Complex.exp_ne_zero _)).hasDerivAt.differentiableAt
    conv at i => arg 3; rw [j hy]
    refine ((i.comp y (p _ hy).differentiableAt).congr_of_eventuallyEq
      ?_).differentiableWithinAt
    filter_upwards [b.mem_nhds hy,(t.continuousAt (b.mem_nhds hy)).eventually
      (d.eventually_left_inverse (Complex.exp_ne_zero _))] with u hu q
    rw [comp_apply,← j hu]
    exact q.symm
  refine ⟨fun x => F x-F z+w,fun _ h =>
    ((reg.analyticOnNhd b _ h).sub analyticAt_const).add analyticAt_const,by simp,?_⟩
  intro x hx
  rw [Complex.exp_add,Complex.exp_sub,j hx,j m,e,div_mul_cancel₀ _ (v _ m)]

theorem exp_unique_real {A B : ℝ → ℂ} (a : Continuous A) (b : Continuous B)
    (e : ∀ x : ℝ, Complex.exp (A x) = Complex.exp (B x)) (w : A 0 = B 0) : A = B :=
  Complex.isCoveringMap_exp.eq_of_comp_eq a b
    (funext fun x => Subtype.ext (e x)) 0 w

end CircleKAM
end
end ANNS.ChapterIII.Dynamics
