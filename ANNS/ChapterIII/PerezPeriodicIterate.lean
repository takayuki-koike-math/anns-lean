module

public import ANNS.ChapterIII.PerezArgumentCount

/-! # ANNS v1.2, III.3.27. Apply the multiplicity count to every positive iterate on K -/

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

open scoped ENat
variable {K : Set ℂ} {f h : OpenPartialHomeomorph ℂ ℂ}

theorem iterate_regular (hk : SiegelCompactum f K) (q : ℕ) :
    AnalyticOnNhd ℂ (f^[q]) K := by
  induction q with
  | zero => exact fun _ _ ↦ analyticAt_id
  | succ q ih =>
    rw [iterate_succ]
    intro z hz
    have hi : f z ∈ K := hk.invariant.subset ⟨z,hz,rfl⟩
    exact (ih _ hi).comp (hk.branches.regular z hz)

theorem iterate_zero (hk : SiegelCompactum f K) (q : ℕ) : f^[q] 0 = 0 :=
  IsFixedPt.iterate hk.branches.fixed q

theorem fixed_multiplicity (hh : ExteriorHolomorphic K h) (hk : SiegelCompactum f K)
    {g : Circle ≃ₜ Circle} {G : ℂ → ℂ} (hG : Collar.Extends g G) {r : ℝ} (hr : 1 < r)
    (hext : ∀ z : ℂ, 1 < ‖z‖ → ‖z‖ < r → G z = h.symm (f (h z)))
    (hg : PreservesUnitOrientation g) {θ : ℝ} (hi : Irrational θ)
    (hrot : unitRotationNumber hg = (θ : AddCircle (1:ℝ))) {q : ℕ} (hq : 0 < q) :
    Zeros K (delta (f^[q])) {0} ∧ analyticOrderAt (delta (f^[q])) 0 = 1 := by
  obtain ⟨d,ho⟩ := outer_iterate hh.toExterior hk hG hr hext hg hi hrot hq
  exact ho.unique hh hk.zero hk.compact hk.connected (iterate_regular hk q) (iterate_zero hk q)

end ANNS.ChapterIII.Dynamics.Perez.Periodic
