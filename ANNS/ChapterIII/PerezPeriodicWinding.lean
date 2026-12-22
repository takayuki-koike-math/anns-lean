module

public import ANNS.ChapterIII.PerezIterateSide

/-! # ANNS v1.2, III.3.27. Winding one for the actual displacement along the exterior contour -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5400
set_option maxHeartbeats 1600000

open Set Filter Function Metric
open scoped Topology Classical
namespace ANNS.ChapterIII.Dynamics.Perez.Periodic

open ANNS.RootContinuity.Rouche

variable {K : Set ℂ} {h : OpenPartialHomeomorph ℂ ℂ} {F V : ℂ → ℂ} {r s : ℝ}

theorem Outer.winding (o : Outer h F V r) (hh : ExteriorHolomorphic K h)
    (hk : 0 ∈ K) (hs : 1 < s) (hr : s < r) :
    HasTurns (fun t ↦ F (h (ringPath s t)) - h (ringPath s t)) 1 := by
  let b := ringPath s
  let a := fun t ↦ V (b t)
  have hb : ∀ t, 1 < ‖b t‖ := ring_outside hs
  have ub (t : ℝ) : ‖b t‖ < r := (ring_norm hs t).trans_lt hr
  have cb : Continuous b := ring_continuous s
  have ca : Continuous a := continuous_iff_continuousAt.mpr fun t ↦
    (o.regular _ (hb t) (ub t)).continuousAt.comp cb.continuousAt
  have eb : b 1 = b 0 := ring_loop s
  have ea : a 1 = a 0 := congrArg V eb
  have ha (t) : 1 < ‖a t‖ := o.outside _ (hb t) (ub t)
  have ne (t) : a t ≠ b t := o.moved (hb t) (ub t)
  have hw : HasTurns (fun t ↦ a t - b t) 1 := displacement ca cb ea eb
    (fun t ↦ norm_pos_iff.mp (zero_lt_one.trans (hb t)))
    (fun t ↦ o.side _ (hb t) (ub t)) (ring_winding hs)
  have e (t) : h (a t) = F (h (b t)) := o.conjugate _ (hb t) (ub t)
  simpa only [e] using image_turns hh hk ca cb ea eb ha hb ne hw

theorem iterate_winding (hh : ExteriorHolomorphic K h)
    {f : OpenPartialHomeomorph ℂ ℂ} (hk : SiegelCompactum f K)
    {g : Circle ≃ₜ Circle} {G : ℂ → ℂ} (hG : Collar.Extends g G) (hr : 1 < r)
    (hext : ∀ z : ℂ, 1 < ‖z‖ → ‖z‖ < r → G z = h.symm (f (h z)))
    (hg : PreservesUnitOrientation g) {θ : ℝ} (hi : Irrational θ)
    (hrot : unitRotationNumber hg = (θ : AddCircle (1:ℝ))) {q : ℕ} (hq : 0 < q) :
    ∃ d : ℝ, 1 < d ∧ ∀ s, 1 < s → s < d →
      HasTurns (fun t ↦ f^[q] (h (ringPath s t)) - h (ringPath s t)) 1 := by
  obtain ⟨d,ho⟩ := outer_iterate hh.toExterior hk hG hr hext hg hi hrot hq
  exact ⟨d,ho.wide,fun _ ↦ ho.winding hh hk.zero⟩

end ANNS.ChapterIII.Dynamics.Perez.Periodic
