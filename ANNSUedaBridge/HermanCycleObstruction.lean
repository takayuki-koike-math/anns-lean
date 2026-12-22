module

public import ANNSUedaBridge.HermanCycleTransport

/-! # ANNS III.3.11. Periodic orbits at arbitrarily small heights preclude analytic conjugacy. -/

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
open Brjuno Renormalization
variable {θ x y z D C A B R r s t u v w L : ℝ} {m n k i j N : ℕ}
open CircleKAM CircleDeg1Lift Complex
variable {V W U : CircleDeg1Liftˣ} {F G H J : ℂ → ℂ} {a b d h ξ ζ : ℂ} {q p : ℕ}
  {f : ℕ → ℂ → ℂ} {ν : ℕ → ℝ}
theorem Loop.rational (u : Loop F p q r) (v : BandLift W J R) (l : r ≤ R)
    (b : ∀ z ∈ band r, J (F z) = J z+θ) : ¬ Irrational θ := by
  obtain ⟨o,z,m,e⟩ := u
  have j (k : ℕ) (hk : k ≤ q) : J (F^[k] z) = J z + k*(θ:ℂ) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [iterate_succ_apply',b _ (m _ (Nat.le_of_succ_le hk)),ih (Nat.le_of_succ_le hk)]
      push_cast
      ring
  have a := j q le_rfl
  have f : z ∈ band R := band_mono l (m 0 (Nat.zero_le _))
  rw [e,← Int.cast_natCast p,v.shift f] at a
  have g := congrArg Complex.re (add_left_cancel a)
  simp only [intCast_re,mul_re,natCast_re,natCast_im,ofReal_re,zero_mul,sub_zero] at g
  exact fun h => (h.intCast_mul (show (q:ℤ) ≠ 0 by omega)).ne_int p
    (by push_cast at g ⊢; exact g.symm)

theorem no_rotation (a : BandLift V F R) (h : Irrational θ)
    (p : ∀ t : ℝ, 0 < t → ∃ i j, Loop F i j t) : ¬ RotationConjugate V θ := by
  intro u
  obtain ⟨_,J,_,t,v,o,l,e⟩ := a.linear_chart u
  obtain ⟨_,_,g⟩ := p t o
  exact g.rational v l e h
end Herman
end
end ANNS.ChapterIII.Dynamics
