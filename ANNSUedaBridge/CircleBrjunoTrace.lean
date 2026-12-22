module

public import ANNSUedaBridge.CircleBrjunoHomeo

/-! # ANNS III.3.11. Holomorphic traces of the chart in both directions. -/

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
variable {K : ℕ → ℂ → ℂ}

theorem Chart.traces (c : Chart H r A B) {g : Circle ≃ₜ Circle}
    (e : ∀ z : Circle, descend H z = (g z:ℂ)) :
    Welding.HolomorphicTrace g ∧ Welding.HolomorphicTrace g.symm := by
  refine ⟨⟨descend H,?_,e⟩,invFunOn (descend H) (turn '' band r),?_,?_⟩
  · intro z
    obtain ⟨x,hx,hz⟩ := c.lies z
    exact hz ▸ c.descend_hol hx
  · intro z
    obtain ⟨x,v⟩ := all_points (g.symm z)
    have w : turn (H x) = z := by
      rw [← c.descend_turn,show turn x = (point x:ℂ) from circle _,v,e,g.apply_symm_apply]
    rw [← w]
    exact c.inverse_hol x
  · intro z
    have w := c.descend_inj.leftInvOn_invFunOn (c.lies (g.symm z))
    rwa [e,g.apply_symm_apply] at w

theorem Chart.real_action (c : Chart H r A B) {g : Circle ≃ₜ Circle}
    (e : ∀ z : Circle, descend H z = (g z:ℂ))
    (b : ∀ x : ℝ, ((V:CircleDeg1Lift) x:ℂ) = H x) (x : ℝ) :
    g (point x) = point ((V:CircleDeg1Lift) x) := by
  apply Subtype.ext
  rw [← e,show (point x:ℂ) = turn x from (circle x).symm,c.descend_turn,← b,circle]
  rfl

end CircleKAM
end
end ANNS.ChapterIII.Dynamics
