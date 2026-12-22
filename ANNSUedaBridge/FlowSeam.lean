module

public import ANNSUedaBridge.FlowAdmissible

/-! # ANNS V.3.6. Continuation across either horizontal seam. -/

@[expose] public section
open Set Filter Function
open scoped Topology Manifold ContDiff Classical
namespace ANNS.ChapterIV.Suspension
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1750000
set_option synthInstance.maxHeartbeats 220000
set_option maxRecDepth 4200


open ANNS.ChapterV ANNS.ChapterV.DiscWeights
open ANNS.ChapterIII
open Metric Pseudoconvexity
namespace Data
variable (S : Data) {z w a : ℂ} {n m : ℕ} {U : Set S.Surface} {R L : ℝ}
open Real

variable {S}

theorem seam_orbit (hz : z ∈ S.strip) (hy : S.τ + z ∈ S.strip)
    (hv : S.Admits (n+1) w) :
    S.point (z,S.orbit (n+1) w) = S.point (S.τ+z,S.orbit n w) := by
  have he : (S.τ+z).im = z.im + S.τ.im := by simp [add_comm]
  refine (S.point_eq ⟨hz,hv _ le_rfl⟩ ⟨hy,hv _ (Nat.le_succ _)⟩).mpr
    ⟨?_,.inr (.inl ⟨he,S.orbit_succ _ _⟩)⟩
  simp only [map_add,S.tau,zero_add]

theorem First.cross (hf : S.First U R L n z w) {y v : ℂ}
    (hy : y ∈ S.strip) (ha : 0 ≤ S.time m y)
    (hv : v ≠ 0) (hb : ‖v‖ ≤ R) (hm : S.Admits m v)
    (ht : S.score L m y v < S.score L n z w) :
    S.point (y,S.orbit m v) ∈ U := by
  by_cases hlo : y.im < 0
  · cases m with
    | zero =>
      unfold time at ha
      rw [Nat.cast_zero,zero_mul,zero_add] at ha
      exact False.elim (hlo.not_ge ha)
    | succ k =>
      have hr : S.Row (S.τ+y) := by
        unfold Row
        rw [Complex.add_im]
        constructor <;> linarith [hy.1,S.upper]
      rw [seam_orbit hy (S.row_strip hr) hm]
      refine (hf.pass (m := k) hr hv hb ?_).2
      unfold score time at ht ⊢
      rw [Complex.add_im]
      rw [Nat.cast_succ] at ht
      linarith only [ht]
  by_cases hhi : S.τ.im < y.im
  · have hr : S.Row (y-S.τ) := by
      unfold Row
      rw [Complex.sub_im]
      constructor <;> linarith [hy.2,S.upper]
    have ht' : S.score L (m+1) (y-S.τ) v < S.score L n z w := by
      unfold score time at ht ⊢
      rw [Nat.cast_succ,Complex.sub_im]
      linarith only [ht]
    have hs := hf.pass hr hv hb ht'
    have e := seam_orbit (S.row_strip hr) (by rwa [add_sub_cancel]) hs.1
    rw [add_sub_cancel] at e
    exact e ▸ hs.2
  exact (hf.pass ⟨le_of_not_gt hlo,le_of_not_gt hhi⟩ hv hb ht).2

end Data

end
end ANNS.ChapterIV.Suspension
