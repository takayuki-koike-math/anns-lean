module

public import ANNSUedaBridge.HermanAbelCoordinate

/-! # ANNS III.3.11. Recover the real coordinate beyond the fundamental interval by the identity theorem. -/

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

theorem Fundamental.continue_on {S : Set ℝ} (a : Fundamental V b) (u : SmoothPair V)
    (p : 0 < (V:CircleDeg1Lift).translationNumber) (j : IsPreconnected S)
    (o : (0:ℝ) ∈ S) (h : AnalyticOnNhd ℝ b S) :
    ∃ A : ℝ ≃o ℝ, Normalizes V A ∧ EqOn A.symm b S := by
  obtain ⟨A,n,e⟩ := a.abel u p
  refine ⟨A,n,?_⟩
  have v : AnalyticOnNhd ℝ A.symm S := fun x _ => n.inv x
  exact v.eqOn_of_preconnected_of_eventuallyEq h j o (by rw [e]; exact a.germ_zero)

theorem fundamental_of_coordinate (V : CircleDeg1Liftˣ) {A : ℝ ≃o ℝ}
    (h : Normalizes V A) : Fundamental V A.symm := by
  refine ⟨fun x _ => h.inv x,fun x _ => ?_,Eventually.of_forall h.inverse⟩
  refine lt_of_le_of_ne A.symm.monotone.deriv_nonneg ?_
  intro q
  have l := deriv_comp x (h.hol _).differentiableAt (h.inv x).differentiableAt
  rw [show A ∘ A.symm = id from funext A.apply_symm_apply,deriv_id,q.symm,mul_zero] at l
  exact one_ne_zero l

theorem fundamental_iff (u : SmoothPair V)
    (p : 0 < (V:CircleDeg1Lift).translationNumber) :
    (∃ b, Fundamental V b) ↔ ∃ A, Normalizes V A := by
  constructor
  · rintro ⟨f,a⟩
    obtain ⟨A,n,_⟩ := a.normalize u p
    exact ⟨A,n⟩
  rintro ⟨A,h⟩
  exact ⟨A.symm,fundamental_of_coordinate V h⟩

end Herman
end
end ANNS.ChapterIII.Dynamics
