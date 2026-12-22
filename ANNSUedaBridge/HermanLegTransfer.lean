module

public import ANNSUedaBridge.HermanLegPartition

/-! # ANNS III.3.11. Transfer of all short complex cycles by one fixed chart. -/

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
open CircleKAM CircleDeg1Lift Complex
open scoped ComplexConjugate
variable {D A M d s t r u v R : ℝ} {V W : CircleDeg1Liftˣ} {F G J K B : ℂ → ℂ}
  {z w x y a b : ℂ} {p q i j n k m : ℕ} {e : ℤ}
theorem shrink_mul_lt_three (l : 1 < A) (v : 0 < t) (p : t < 2) :
    shrink A * t < 3 := by
  have j : 5/4/A ≤ 5/(4:ℝ) := div_le_self (by norm_num) l.le
  rw [shrink]
  nlinarith only [mul_le_mul_of_nonneg_right j v.le,p]

theorem OrbitChart.transfer (c : OrbitChart A (raiseLift A F) G K)
    (a : BoundedLift V F (Int.fract A) s) (l : 2 ≤ s)
    (b : BandLift W G r) (u : 3 ≤ r) (v : 0 < t) (e : t < 2) (h : Loop F p q t) :
    Loop G q (p + digitNat A * q) (shrink A * t) := by
  have t₀ := e.le.trans l
  exact (c.returns e.le).loop a.raise.bandLift b t₀
    ((shrink_mul_lt_three c.long v e).le.trans u) (h.raised a.bandLift t₀ c.long)
    (by have j := Nat.mul_pos (digitNat_pos c.long) h.1; omega)

theorem OrbitChart.transfers (c : OrbitChart A (raiseLift A F) G K)
    (a : BoundedLift V F (Int.fract A) s) (l : 2 ≤ s)
    (b : BandLift W G r) (u : 3 ≤ r)
    (w : 1000*s ≤ A → ∃ ξ ∈ band (1/2), G ξ = ξ) : Transfers A s F G := by
  refine ⟨?_,fun v e h => c.transfer a l b u v e h⟩
  intro h
  obtain ⟨_,d,e⟩ := w h
  exact loop_seed d e
end Herman
end
end ANNS.ChapterIII.Dynamics
