module

public import ANNSUedaBridge.HermanCycleUnit

/-! # ANNS III.3.11. A bounded lift for the exact angle on every sufficiently interior band. -/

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
variable {Uₙ : ℕ → CircleDeg1Liftˣ}

theorem InteriorLimit.bounded (b : InteriorLimit f F R) (v : ∀ n, BoundedLift (Uₙ n) (f n) θ R)
    (p : 0 < r) (l : r+2 < R) : ∃ V, BoundedLift V F θ r := by
  have i : band (r+2) ⊆ strip R := fun z hz => lt_of_le_of_lt (show |z.im| ≤ r+2 from hz) l
  have t : band r ⊆ band (r+2) := band_mono (by linarith)
  have h := b.hol.mono i
  obtain ⟨T,e⟩ := b.lift v
  have a : Signal (motion F θ) (r+2) 1 := by
    refine ⟨by linarith,fun z hz => (h z hz).sub (analyticAt_id.add analyticAt_const),?_,
      fun z hz => b.interior v (i hz)⟩
    intro z hz
    rw [motion,lift_period (by linarith) h T e z hz,motion]
    abel
  have j := motion_injective a
  obtain ⟨V,rfl⟩ := unit_of_axis p.le (h.mono t) j e
  exact ⟨V,⟨p,h.mono t,j,e,b.number v e⟩,fun z hz => a.bound z (t hz)⟩
end Herman
end
end ANNS.ChapterIII.Dynamics
