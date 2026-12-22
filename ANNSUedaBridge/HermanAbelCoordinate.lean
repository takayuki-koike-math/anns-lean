module

public import ANNSUedaBridge.HermanAbelEnds

/-! # ANNS III.3.11. The Abel coordinate exists with the given local representative. -/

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
namespace Herman
open CircleKAM CircleDeg1Lift
variable {V W : CircleDeg1Liftˣ} {b c : ℝ → ℝ} {x y t α r : ℝ} {m n : ℤ} {k : ℕ}

theorem Fundamental.abel (a : Fundamental V b) (u : SmoothPair V)
    (p : 0 < (V:CircleDeg1Lift).translationNumber) :
    ∃ A : ℝ ≃o ℝ, Normalizes V A ∧ ⇑A.symm = prolong V b := by
  let L := StrictMono.orderIsoOfSurjective _ (a.increases u) (a.onto u p)
  have h (x : ℝ) : AnalyticAt ℝ L x := a.smooth u x
  have d (x : ℝ) : 0 < deriv L x := a.positive u x
  have e (x : ℝ) : L (x+1) = (V:CircleDeg1Lift) (L x) := prolong_next V b x
  refine ⟨L.symm,⟨?_,h,?_⟩,rfl⟩
  · intro x
    have z : AnalyticAt ℝ (L.symm ∘ L) (L.symm x) := by
      rw [show L.symm ∘ L = id from funext L.symm_apply_apply]
      exact analyticAt_id
    have t := (analyticAt_comp_iff_of_deriv_ne_zero (h _) (d _).ne').mp z
    change AnalyticAt ℝ L.symm (L (L.symm x)) at t
    rwa [L.apply_symm_apply] at t
  intro x
  apply L.injective
  rw [L.apply_symm_apply,e,L.apply_symm_apply]

theorem Fundamental.normalize (a : Fundamental V b) (u : SmoothPair V)
    (p : 0 < (V:CircleDeg1Lift).translationNumber) :
    ∃ A : ℝ ≃o ℝ, Normalizes V A ∧ EqOn A.symm b (Icc 0 1) := by
  obtain ⟨A,h,j⟩ := a.abel u p
  exact ⟨A,h,fun x i => (congrFun j x).trans (a.closed i)⟩

end Herman
end
end ANNS.ChapterIII.Dynamics
