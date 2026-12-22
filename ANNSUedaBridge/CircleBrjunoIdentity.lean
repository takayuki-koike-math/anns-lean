module

public import ANNSUedaBridge.CircleBrjunoLimitEquation

/-! # ANNS III.3.11. Uniqueness from the real axis and degree one throughout the band. -/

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

theorem band_convex (r : ℝ) : Convex ℝ (band r) := by
  rw [show band r = {z : ℂ | -r ≤ z.im} ∩ {z : ℂ | z.im ≤ r} by
    ext z; change |z.im| ≤ r ↔ -r ≤ z.im ∧ z.im ≤ r; exact abs_le]
  exact (convex_halfSpace_im_ge _).inter (convex_halfSpace_im_le _)

theorem band_identity (hr : 0 ≤ r) (a : AnalyticOnNhd ℂ F (band r))
    (b : AnalyticOnNhd ℂ H (band r)) (e : ∀ x : ℝ, F x = H x) :
    EqOn F H (band r) := by
  have t : Tendsto Complex.ofReal (𝓝[≠] (0:ℝ)) (𝓝[≠] ((0:ℝ):ℂ)) :=
    Complex.continuous_ofReal.continuousWithinAt.tendsto_nhdsWithin (fun _ h => by simp_all)
  exact a.eqOn_of_preconnected_of_frequently_eq b (band_convex r).isPreconnected
    (real_mem hr 0) (t.frequently (Frequently.of_forall e))

theorem lift_period (hr : 0 ≤ r) (a : AnalyticOnNhd ℂ F (band r))
    (f : CircleDeg1Lift) (l : ∀ x : ℝ, F x = (f x : ℂ)) :
    ∀ z ∈ band r, F (z+1) = F z + 1 := by
  have u : AnalyticOnNhd ℂ (fun z => F (z+1)) (band r) :=
    fun z hz => (a _ (succ hz)).comp (f := fun z : ℂ => z+1) (analyticAt_id.add analyticAt_const)
  have b : AnalyticOnNhd ℂ (fun z => F z + 1) (band r) := fun z hz => (a z hz).add analyticAt_const
  have e (x : ℝ) : F ((x:ℂ)+1) = F x + 1 := by
    rw [← ofReal_one,← ofReal_add,l,l,f.map_add_one,ofReal_add]
  exact fun _ hx => band_identity hr u b e hx

end CircleKAM
end
end ANNS.ChapterIII.Dynamics
