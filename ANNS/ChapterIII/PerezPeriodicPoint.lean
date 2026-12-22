module

public import ANNS.ChapterIII.PerezPeriodicExternal
public import ANNS.ChapterIII.PerezRotationDynamics

/-! # ANNS v1.2, III.3.27. III.3.27 from (266) for the given normalized exterior chart -/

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

variable {K : Set ℂ} {f h : OpenPartialHomeomorph ℂ ℂ} {θ : ℝ}

/-- III.3.27 with exactly the rotation input used by dense_orbits_of_266.
The equality of rotation classes belongs to the construction of III.3.18. -/
theorem periodic_of_266 (hh : ExteriorHolomorphic K h)
    (hk : SiegelCompactum f K) (hi : Irrational θ)
    (rot : ∀ (g : Circle ≃ₜ Circle) (G : ℂ → ℂ) (r : ℝ) (hg : PreservesUnitOrientation g),
      1 < r → Collar.Extends g G →
      (∀ z : ℂ, 1 < ‖z‖ → ‖z‖ < r → G z = h.symm (f (h z))) →
      unitRotationNumber hg = (θ : AddCircle (1:ℝ)))
    {q : ℕ} (hq : 0 < q) {x : ℂ} (hx : x ∈ K) :
    IsPeriodicPt f q x ↔ x = 0 := by
  obtain ⟨g,G,H,r,hg,hr,_,hG,_,hext,_⟩ := lemma_3_20 hh hk.compact hk.connected.nonempty
    hk.branches.source hk.invariant hk.branches.regular hk.branches.inverse
  exact periodic_of_external_rotation hh hk hG hr hext hg hi (rot g G r hg hr hG hext) hq hx

theorem periodic_set_of_266 (hh : ExteriorHolomorphic K h)
    (hk : SiegelCompactum f K) (hi : Irrational θ)
    (rot : ∀ (g : Circle ≃ₜ Circle) (G : ℂ → ℂ) (r : ℝ) (hg : PreservesUnitOrientation g),
      1 < r → Collar.Extends g G →
      (∀ z : ℂ, 1 < ‖z‖ → ‖z‖ < r → G z = h.symm (f (h z))) →
      unitRotationNumber hg = (θ : AddCircle (1:ℝ))) :
    {x ∈ K | ∃ q : ℕ, 0 < q ∧ IsPeriodicPt f q x} = {0} := by
  obtain ⟨g,G,H,r,hg,hr,_,hG,_,hext,_⟩ := lemma_3_20 hh hk.compact hk.connected.nonempty
    hk.branches.source hk.invariant hk.branches.regular hk.branches.inverse
  exact periodic_set_of_external_rotation hh hk hG hr hext hg hi (rot g G r hg hr hG hext)

end ANNS.ChapterIII.Dynamics.Perez
