module

public import ANNS.ChapterI.FourierGraph

/-! # ANNS I.6.7 — a lower bound independent of the projection
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
open Set Function Topology
open scoped ENNReal

namespace ANNS.Uncomplemented
open Module

variable {n : ℕ} [NeZero n]

/-- Every linear projection onto the graph has norm at least √n / 2.
The first block of the projection is A x + B y. Its restriction to the graph
gives A + B T = 1. Cyclicity bounds the two traces using T A and B. -/
theorem projection_bound (P : Module.End ℂ (Block n × Block n))
    (hg : ∀ z, (P z).2 = transform n (P z).1)
    (hi : ∀ x, P (x, transform n x) = (x, transform n x))
    {C : ℝ} (hc : 0 ≤ C) (hp : ∀ z, ‖P z‖ ≤ C * ‖z‖) :
    Real.sqrt n ≤ 2 * C := by
  let T := transform n
  let A : Module.End ℂ (Block n) := (LinearMap.fst _ _ _).comp (P.comp (LinearMap.inl _ _ _))
  let B : Module.End ℂ (Block n) := (LinearMap.fst _ _ _).comp (P.comp (LinearMap.inr _ _ _))
  have he : A + B.comp T.toLinearMap = LinearMap.id := by
    refine LinearMap.ext fun x ↦ ?_
    change (P (x,0)).1 + (P (0,T x)).1 = x
    rw [← show (P (x,0) + P (0,T x)).1 = (P (x,0)).1 + (P (0,T x)).1 from rfl, ← map_add]
    simpa [T] using congrArg Prod.fst (hi x)
  have hA : ‖LinearMap.trace ℂ _ A‖ ≤ n * (C * (Real.sqrt n)⁻¹) := by
    rw [← LinearMap.trace_conj' A T]
    apply trace_bound
    intro i
    let v := T.symm (Pi.single i 1)
    change ‖transform n (P (v,0)).1‖ ≤ _
    rw [← hg]
    exact (norm_snd_le _).trans ((hp _).trans
      (mul_le_mul_of_nonneg_left (by simpa [v,T] using inverse_column i) hc))
  have hB : ‖LinearMap.trace ℂ _ (B.comp T.toLinearMap)‖ ≤ n * (C * (Real.sqrt n)⁻¹) := by
    apply trace_bound
    intro i
    let v := T (Pi.single i 1)
    change ‖(P (0,v)).1‖ ≤ _
    exact (norm_fst_le _).trans ((hp _).trans
      (mul_le_mul_of_nonneg_left (by simpa [v,T] using column i) hc))
  have h := (norm_add_le _ _).trans (add_le_add hA hB)
  rw [← map_add, he, LinearMap.trace_id, finrank_pi, ZMod.card, Complex.norm_natCast] at h
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hs : 0 < Real.sqrt n := by positivity
  field_simp at h
  linarith

end ANNS.Uncomplemented
