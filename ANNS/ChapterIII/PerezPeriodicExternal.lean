module

public import ANNS.ChapterIII.PerezPeriodicIterate

/-! # ANNS v1.2, III.3.27. III.3.27 for the external map supplied by the construction -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5400
set_option maxHeartbeats 1600000

open Set Filter Function Metric
open scoped Topology Classical
namespace ANNS.ChapterIII.Dynamics.Perez

variable {K : Set ℂ} {f h : OpenPartialHomeomorph ℂ ℂ}
    {g : Circle ≃ₜ Circle} {G : ℂ → ℂ} {r θ : ℝ}

/-- It suffices to know (266) for a single positive external representative. -/
theorem periodic_of_external_rotation (hh : ExteriorHolomorphic K h)
    (hk : SiegelCompactum f K) (hG : Collar.Extends g G)
    (hr : 1 < r) (hext : ∀ z : ℂ, 1 < ‖z‖ → ‖z‖ < r → G z = h.symm (f (h z)))
    (hg : PreservesUnitOrientation g) (hi : Irrational θ)
    (rot : unitRotationNumber hg = (θ : AddCircle (1:ℝ)))
    {q : ℕ} (hq : 0 < q) {x : ℂ} (hx : x ∈ K) :
    IsPeriodicPt f q x ↔ x = 0 := by
  have h0 := (Periodic.fixed_multiplicity hh hk hG hr hext hg hi rot hq).1
  have eq : IsPeriodicPt f q x ↔ Periodic.delta (f^[q]) x = 0 := sub_eq_zero.symm
  have ep := h0 x
  rw [Finset.mem_singleton,and_iff_right hx] at ep
  exact eq.trans ep.symm

/-- As a subset of the plane, with all possible positive periods allowed. -/
theorem periodic_set_of_external_rotation (hh : ExteriorHolomorphic K h)
    (hk : SiegelCompactum f K) (hG : Collar.Extends g G)
    (hr : 1 < r) (hext : ∀ z : ℂ, 1 < ‖z‖ → ‖z‖ < r → G z = h.symm (f (h z)))
    (hg : PreservesUnitOrientation g) (hi : Irrational θ)
    (rot : unitRotationNumber hg = (θ : AddCircle (1:ℝ))) :
    {x ∈ K | ∃ q : ℕ, 0 < q ∧ IsPeriodicPt f q x} = {0} := by
  ext x
  constructor
  · rintro ⟨hx,q,hq,hx'⟩
    exact (periodic_of_external_rotation hh hk hG hr hext hg hi rot hq hx).mp hx'
  intro hx
  obtain rfl : x = 0 := hx
  exact ⟨hk.zero,1,one_pos,Periodic.iterate_zero hk 1⟩

end ANNS.ChapterIII.Dynamics.Perez
