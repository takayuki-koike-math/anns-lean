module

public import ANNS.ChapterIII.PerezIterateCollar
public import ANNS.ChapterIII.PerezIterateConjugacy

/-! # ANNS v1.2, III.3.27. A simultaneous collar for the q-th iterate, with no displacement zeros -/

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

variable {g : Circle ≃ₜ Circle} {G : ℂ → ℂ} {K : Set ℂ} {θ r s : ℝ}
    {f h : OpenPartialHomeomorph ℂ ℂ} {q : ℕ}

structure Outer (h : OpenPartialHomeomorph ℂ ℂ) (F V : ℂ → ℂ) (r : ℝ) : Prop where
  wide : 1 < r
  regular : ∀ z, 1 < ‖z‖ → ‖z‖ < r → AnalyticAt ℂ V z
  outside : ∀ z, 1 < ‖z‖ → ‖z‖ < r → 1 < ‖V z‖
  conjugate : ∀ z, 1 < ‖z‖ → ‖z‖ < r → h (V z) = F (h z)
  side : ∀ z, 1 < ‖z‖ → ‖z‖ < r → (V z / z).re < 1

theorem outer_iterate (hh : Exterior K h) (hk : SiegelCompactum f K)
    (hG : Collar.Extends g G) (hr : 1 < r)
    (hext : ∀ z : ℂ, 1 < ‖z‖ → ‖z‖ < r → G z = h.symm (f (h z)))
    (hg : PreservesUnitOrientation g) (hi : Irrational θ)
    (hrot : unitRotationNumber hg = (θ : AddCircle (1:ℝ))) (hq : 0 < q) :
    ∃ d, Outer h (f^[q]) (G^[q]) d := by
  obtain ⟨d,hd,ha⟩ := thin (fun z ↦ (side_near hG hg hi hrot hq z).and
    (iterated hh hk hG hr hext q z))
  exact ⟨d,hd,fun z h₁ h₂ ↦ (ha z h₁ h₂).1.1,
    fun z h₁ h₂ ↦ ((ha z h₁ h₂).2 h₁).1,
    fun z h₁ h₂ ↦ ((ha z h₁ h₂).2 h₁).2,
    fun z h₁ h₂ ↦ (ha z h₁ h₂).1.2⟩

namespace Outer

variable {V F : ℂ → ℂ} (o : Outer h F V r)
include o

theorem moved {z : ℂ} (hz : 1 < ‖z‖) (hr : ‖z‖ < r) : V z ≠ z := by
  have ne := norm_pos_iff.mp (zero_lt_one.trans hz)
  intro e
  have lt := o.side z hz hr
  rw [e,div_self ne,Complex.one_re] at lt
  exact lt_irrefl _ lt

theorem image_moved (hh : Exterior K h) {z : ℂ} (hz : 1 < ‖z‖) (hr : ‖z‖ < r) :
    F (h z) - h z ≠ 0 := by
  rw [← o.conjugate z hz hr]
  exact sub_ne_zero.mpr fun e ↦ o.moved hz hr
    (h.injOn (hh.source_iff.mpr (o.outside z hz hr)) (hh.source_iff.mpr hz) e)

end Outer

end ANNS.ChapterIII.Dynamics.Perez.Periodic
