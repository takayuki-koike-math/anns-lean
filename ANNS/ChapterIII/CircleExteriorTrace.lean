module

public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import ANNS.ChapterIII.CircleNormalSpeed

/-! # Positive real analytic circle traces -/

@[expose] public section

open Filter Function Topology Set Metric

namespace ANNS.ChapterIII.Dynamics.Collar

noncomputable section

variable {g : Circle ≃ₜ Circle} {G H : ℂ → ℂ}

theorem increasing_orientation {f : ℝ → ℝ} (hc : Continuous f)
    (hm : StrictMono f) (hl : ∀ t, proj (f t) = g (proj t)) :
    PreservesUnitOrientation g := by
  have ht (t : ℝ) : (f t : AddCircle (1:ℝ)) = toTurns g t := by
    apply unitCircleEquiv.injective
    change unitCircleEquiv (f t) =
      unitCircleEquiv (unitCircleEquiv.symm (g (unitCircleEquiv t)))
    rw [unitCircleEquiv.apply_symm_apply,unitCircleEquiv_coe,unitCircleEquiv_coe]
    exact hl t
  have hper (x : ℝ) : f (x+1) = f x + 1 := by
    have h : ((f (x+1) - f x : ℝ) : AddCircle (1:ℝ)) = 0 := by
      rw [AddCircle.coe_sub,ht,ht,AddCircle.coe_add_period,sub_self]
    obtain ⟨k,hk⟩ := (AddCircle.coe_eq_zero_iff _).mp h
    simp only [zsmul_eq_mul,mul_one] at hk
    have hk' : 0 < (k:ℝ) := by rw [hk]; exact sub_pos.mpr (hm (by linarith))
    have hk1 : (1:ℝ) ≤ k := by
      have hk2 : 0 < k := by exact_mod_cast hk'
      exact_mod_cast (show 1 ≤ k by omega)
    apply le_antisymm _ (by linarith)
    by_contra! hbad
    obtain ⟨y,_,hy⟩ := intermediate_value_Icc (a := x) (b := x + 1) (by linarith)
      hc.continuousOn (show f x + 1 ∈ Icc (f x) (f (x+1)) from ⟨by linarith,hbad.le⟩)
    have hxy := hm.lt_iff_lt.mp (show f x < f y by linarith)
    have hyx := hm.lt_iff_lt.mp (show f y < f (x+1) by linarith)
    have hco : (y:AddCircle (1:ℝ)) = x := by
      apply (toTurns g).injective
      rw [← ht,← ht,hy,AddCircle.coe_add_period]
    exact hxy.ne' ((AddCircle.coe_eq_coe_iff_of_mem_Ico
      (show y ∈ Ico x (x+1) from ⟨hxy.le,hyx⟩) ⟨le_rfl,by linarith⟩).mp hco)
  let F : CircleDeg1Lift := ⟨⟨f,hm.monotone⟩,hper⟩
  have hb : Bijective F := ⟨hm.injective,F.continuous_iff_surjective.mp hc⟩
  refine (unitOrientation_iff_lift g).mpr ⟨(CircleDeg1Lift.isUnit_iff_bijective.mpr hb).unit,?_⟩
  funext z
  obtain ⟨a,rfl⟩ := unitCircleEquiv.surjective z
  rw [← coe_turn a,unitCircleEquiv_coe,unitCircleMap_projection]
  exact hl (turn a)

theorem analytic_of_extensions (hG : Extends g G) (hH : Extends g.symm H)
    (hg : PreservesUnitOrientation g) : RealAnalytic g hg := by
  refine ⟨lift_analytic hG _ (CircleDeg1Lift.toOrderIso (unitOrientationLift hg)).continuous
    (unitOrientationLift_projection hg),
    lift_analytic hH _ (CircleDeg1Lift.toOrderIso (unitOrientationLift hg)⁻¹).continuous ?_⟩
  intro t
  apply g.injective
  unfold proj
  rw [g.apply_symm_apply, ← unitOrientationLift_projection hg]
  change Circle.exp (2 * Real.pi * (↑(unitOrientationLift hg) * ↑(unitOrientationLift hg)⁻¹ :
    CircleDeg1Lift) t) = _
  simp

theorem exterior_trace (hG : Extends g G) (hH : Extends g.symm H)
    (hs : ∀ z : Circle, ∀ᶠ s : ℝ in 𝓝[>] (1:ℝ), 1 ≤ ‖G ((s:ℂ)*z)‖) :
    ∃ hg : PreservesUnitOrientation g, RealAnalytic g hg := by
  obtain ⟨f,hc,hf⟩ := lift_exists g
  have hd : Differentiable ℝ f := fun t => (lift_analytic hG f hc hf t).differentiableAt
  have hm := strictMono_of_deriv_pos (lift_deriv_pos hG hH hs hd hf)
  have hg := increasing_orientation hc hm hf
  exact ⟨hg,analytic_of_extensions hG hH hg⟩

end
end ANNS.ChapterIII.Dynamics.Collar
