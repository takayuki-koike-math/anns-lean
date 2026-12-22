module

public import ANNSUedaBridge.WideEquivalence
public import ANNSUedaBridge.WeldingUnivalent

/-! # ANNS III.3.11. Analyticity of both real lifts follows from injectivity on a band. -/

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
namespace CircleKAM
open Brjuno
variable {θ A B C M R r s d q k x y : ℝ} {n j i m : ℕ}
open Complex Renormalization MeasureTheory
open scoped ComplexConjugate
variable {z w : ℂ} {F G H U : ℂ → ℂ} {l p : ℤ}
variable {f H₀ X : CircleDeg1Lift}
variable {V : CircleDeg1Liftˣ} {W : ℝ}

variable {t ν ε : ℝ}

theorem Wide.real_analytic (a : Wide V F θ r) :
    AnalyticOnNhd ℝ (V:CircleDeg1Lift) univ ∧
    AnalyticOnNhd ℝ (↑V⁻¹:CircleDeg1Lift) univ := by
  let f := (V:CircleDeg1Lift)
  let g := (↑V⁻¹:CircleDeg1Lift)
  have u : OnAxis F := fun x => by rw [a.real,conj_ofReal]
  have j : ∀ x : ℝ, AnalyticAt ℂ F x := fun x => a.hol _ (real_mem a.pos.le x)
  have v : (f : ℝ → ℝ) = fun x : ℝ => (F x).re := funext fun x => by
    rw [a.real,ofReal_re]
  have p : AnalyticOnNhd ℝ f univ := by
    rw [v]
    exact fun x _ => (j x).re_ofReal
  have q (x : ℝ) : deriv f x ≠ 0 := by
    have n : band r ∈ 𝓝 (x:ℂ) := mem_of_superset
      ((strip_open r).mem_nhds (show (x:ℂ) ∈ strip r by simpa [strip] using a.pos))
      (fun _ h => (show _ < r from h).le)
    rw [v,(j x).differentiableAt.hasDerivAt.real_of_complex.deriv]
    intro e
    apply Welding.univalent_deriv (j x) n a.inj
    rw [← (u.derivative j).real x,e,ofReal_zero]
  refine ⟨p,?_⟩
  intro x _
  have h : AnalyticAt ℝ (g ∘ f) (g x) := by
    rw [show (g:ℝ → ℝ) ∘ f = id from funext (CircleDeg1Lift.units_inv_apply_apply V)]
    exact analyticAt_id
  have e : f (g x) = x := CircleDeg1Lift.units_apply_inv_apply V x
  have t := (analyticAt_comp_iff_of_deriv_ne_zero (p _ (mem_univ (g x))) (q _)).mp h
  change AnalyticAt ℝ g (f (g x)) at t
  rwa [e] at t

end CircleKAM
end
end ANNS.ChapterIII.Dynamics
