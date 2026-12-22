module

public import ANNSUedaBridge.HermanStripThreshold
public import ANNSUedaBridge.CircleBrjunoUnivalent

/-! # ANNS III.3.11. Analytic lift and its inverse for the quantitative threshold. -/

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
open Brjuno
variable {θ A B C M R r s d q k x y : ℝ} {n j i m : ℕ}
open Complex Renormalization MeasureTheory
open scoped ComplexConjugate
variable {z w : ℂ} {F G H U : ℂ → ℂ} {l p : ℤ}
variable {f H₀ X : CircleDeg1Lift}
variable {V : CircleDeg1Liftˣ} {W : ℝ}

variable {t ν ε : ℝ}
variable {K : ℕ → ℂ → ℂ}

theorem Wide.phi_lift (u : Wide V F θ r) (h : Irrational θ) (b : IsBrjuno θ)
    (p : sufficientWidth θ ≤ r) :
    ∃ (H : ℂ → ℂ) (L : CircleDeg1Liftˣ),
      Chart H (r/3) (r/96) (1/2) ∧ InjOn H (band (r/3)) ∧
      (∀ z ∈ band (r/3), F (H z) = H (z+θ)) ∧
      (∀ x : ℝ, (((L:CircleDeg1Lift) x):ℂ) = H x) ∧
      AnalyticOnNhd ℝ (L:CircleDeg1Lift) univ ∧
      AnalyticOnNhd ℝ (↑L⁻¹:CircleDeg1Lift) univ ∧
      ∀ x : ℝ, (V:CircleDeg1Lift) ((L:CircleDeg1Lift) x) = (L:CircleDeg1Lift) (x+θ) := by
  obtain ⟨H,c,w⟩ := u.phi_chart h b p
  obtain ⟨L,j,s,t⟩ := c.real_unit
  refine ⟨H,L,c,c.univalent,w,j,s,t,?_⟩
  intro x
  apply Complex.ofReal_injective
  rw [← u.real,j x,w _ (real_mem c.pos.le x),j (x+θ),ofReal_add]

/-- All constants are absolute. The angle enters only through its Gauss sum. -/
theorem conjugacy_at_width (h : Irrational θ) (b : IsBrjuno θ)
    (n : (V:CircleDeg1Lift).translationNumber = θ)
    (a : DifferentiableOn ℂ F (strip R)) (i : InjOn F (strip R))
    (e : ∀ x : ℝ, F x = ((V:CircleDeg1Lift) x:ℂ))
    (v : sufficientWidth θ < R) :
    ∃ H, Chart H (sufficientWidth θ/3) (sufficientWidth θ/96) (1/2) ∧
      ∀ z ∈ band (sufficientWidth θ/3), F (H z) = H (z+θ) := by
  have p : 0 < sufficientWidth θ := by linarith [threshold_large h]
  have j : band (sufficientWidth θ) ⊆ strip R :=
    fun _ hz => (show _ ≤ sufficientWidth θ from hz).trans_lt v
  have m : Wide V F θ (sufficientWidth θ) :=
    ⟨p,fun _ hz => a.analyticAt ((strip_open _).mem_nhds (j hz)),i.mono j,e,n⟩
  exact m.phi_chart h b le_rfl

end CircleKAM
end
end ANNS.ChapterIII.Dynamics
