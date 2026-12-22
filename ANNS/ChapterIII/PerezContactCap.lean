module

public import ANNS.ChapterIII.PerezContactCollar

/-! # ANNS III.3.24. Truncating an exterior radius without moving K. -/

@[expose] public section
noncomputable section
open Set Function TopologicalSpace Filter Metric
open scoped Topology Classical ENNReal
namespace ANNS.ChapterIII.Dynamics.Perez

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false

variable {f h : OpenPartialHomeomorph ℂ ℂ} {U K V : Set ℂ} {θ R r s : ℝ}
    {φ H G : ℂ → ℂ} {x z w : ℂ}

namespace DiscCollar

/-- Radial truncation in the parameter plane. -/
def cap (r : ℝ) (z : ℂ) : ℂ := (min r ‖z‖ / ‖z‖) • z

theorem cap_norm (b : 1 < r) (e : 1 < ‖z‖) :
    ‖cap r z‖ = min r ‖z‖ := by
  have hn := zero_lt_one.trans e
  rw [cap,norm_smul,Real.norm_of_nonneg (by have := zero_lt_one.trans b; positivity),
    div_mul_cancel₀ _ hn.ne']

theorem cap_ring (b : 1 < r) (e : z ∈ ringSet R) : cap r z ∈ ringSet R := by
  have hn := cap_norm b e.1
  exact ⟨hn.symm ▸ lt_min b e.1,hn.trans_lt ((min_le_right _ _).trans_lt e.2)⟩

theorem cap_below (b : 1 < r) (e : 1 < ‖z‖) (l : r < s) : cap r z ∈ ringSet s := by
  have hn := cap_norm b e
  exact ⟨hn.symm ▸ lt_min b e,hn.trans_lt ((min_le_left _ _).trans_lt l)⟩

theorem cap_fixed (e : 1 < ‖z‖) (l : ‖z‖ ≤ r) : cap r z = z := by
  rw [cap,min_eq_right l,div_self (zero_lt_one.trans e).ne',one_smul]

/-- In the physical plane the compactum is fixed pointwise. -/
def trim (K : Set ℂ) (h : OpenPartialHomeomorph ℂ ℂ) (r : ℝ) (x : ℂ) : ℂ :=
  if x ∈ K then x else h (cap r (h.symm x))

theorem trim_image (a : Param K h R) (e : z ∈ ringSet R) (r : ℝ) :
    trim K h r (h z) = h (cap r z) := by
  rw [trim,ite_eq_right (a.avoids z e),h.left_inv (a.source e)]

theorem trim_id (a : Param K h R) (l : s ≤ R) (k : s ≤ r)
    (hx : x ∈ domain K h s) : trim K h r x = x := by
  rcases hx with hx | ⟨z,hz,rfl⟩
  · exact ite_eq_left hx
  rw [trim_image a (ring_mono l hz),cap_fixed hz.1 (hz.2.le.trans k)]

theorem trim_self (a : Param K h R) (b : 1 < r) (hx : x ∈ domain K h R) :
    trim K h r x ∈ domain K h R := by
  rcases hx with hx | ⟨z,hz,rfl⟩
  · rw [trim,ite_eq_left hx];exact Or.inl hx
  rw [trim_image a hz]
  exact Or.inr (mem_image_of_mem h (cap_ring b hz))

theorem trim_into (a : Param K h R) (b : 1 < r) (l : r < s) (hx : x ∈ domain K h R) :
    trim K h r x ∈ domain K h s := by
  rcases hx with hx | ⟨z,hz,rfl⟩
  · rw [trim,ite_eq_left hx];exact Or.inl hx
  rw [trim_image a hz]
  exact Or.inr (mem_image_of_mem h (cap_below b hz.1 l))

end DiscCollar

end ANNS.ChapterIII.Dynamics.Perez
