module

public import ANNSUedaBridge.HermanLegCycle

/-! # ANNS III.3.11. Restore the integral part of the translation number. -/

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
def raiseLift (A : ℝ) (F : ℂ → ℂ) (z : ℂ) := (⌊A⌋:ℂ) + F z

theorem BoundedLift.raise (a : BoundedLift V F (Int.fract A) s) :
    BoundedLift (rigid ⌊A⌋ * V) (raiseLift A F) A s := by
  have j := a.add_int ⌊A⌋
  rw [add_comm (⌊A⌋:ℝ),Int.fract_add_floor] at j
  exact j

theorem BandLift.raised_iterate (a : BandLift V F s)
    (v : ∀ i ≤ q, F^[i] z ∈ band t) (u : t ≤ s) (l : n ≤ q) (A : ℝ) :
    (raiseLift A F)^[n] z = F^[n] z + ((⌊A⌋ * (n:ℤ):ℤ):ℂ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e := Nat.le_of_succ_le l
    rw [iterate_succ_apply',raiseLift,ih e,a.shift (band_mono u (v n e)),
      iterate_succ_apply']
    push_cast
    ring

theorem Loop.raised (a : BandLift V F s) (b : Loop F p q t) (u : t ≤ s) (l : 1 < A) :
    Loop (raiseLift A F) (p + digitNat A * q) q t := by
  obtain ⟨e,z,h,g⟩ := b
  refine ⟨e,z,fun i j => ?_,?_⟩
  · rw [a.raised_iterate h u j]
    simpa only [ofReal_intCast] using shifted (h i j) (↑(⌊A⌋ * (i:ℤ):ℤ):ℝ)
  have m : (digitNat A:ℤ) = ⌊A⌋ := Int.natCast_floor_eq_floor (by linarith)
  rw [a.raised_iterate h u le_rfl,g,← m]
  push_cast
  ring
end Herman
end
end ANNS.ChapterIII.Dynamics
