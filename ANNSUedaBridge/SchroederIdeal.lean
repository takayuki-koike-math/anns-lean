module

public import ANNSUedaBridge.SchroederOrder

/-! # ANNS IV.7.3. Congruent defining functions and division by a local generator. -/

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
open ANNS.ChapterIII.SmallCycles SmoothCurve
namespace Data
variable (S : Data) (hu : ‖S.μ‖ = 1) (ha : Aperiodic S.μ)
variable {n m : ℕ} {a b : ℂ} {x : S.Surface}

def inputAt (hu : ‖S.μ‖ = 1) (ha : Aperiodic S.μ) (n : ℕ)
    (hx : x ∈ S.center) (hi : x ∈ (S.chart a).source) : Stalk x :=
  SmoothCurve.germ (S.stage hu ha n).toCover a x (S.stage_domain hu ha n hx hi)

theorem inputAt_zero (hx : x ∈ S.center) (hi : x ∈ (S.chart a).source) :
    S.inputAt hu ha 0 hx hi = SmoothCurve.germ S.cover a x hi := by
  apply Subtype.ext
  apply Filter.Germ.coe_eq.mpr
  change ∀ᶠ y in 𝓝ˢ ({x} : Set S.Surface),
    (S.germ.tower ha 0).coord.e (S.wcoord a y) = S.wcoord a y
  rw [S.germ.tower_zero ha]
  exact Eventually.of_forall (fun _ => rfl)

theorem compatible_input (h : m ≤ n) (hx : x ∈ S.center)
    (hi : x ∈ (S.chart a).source) :
    S.inputAt hu ha n hx hi - S.inputAt hu ha m hx hi ∈ ideal S.center x ^ (m+2) := by
  induction h with
  | refl => rw [sub_self]; exact Ideal.zero_mem _
  | @step n h ih =>
    change m ≤ n at h
    let c := (S.germ.tower ha n).correction
    have e : S.inputAt hu ha (n+1) hx hi - S.inputAt hu ha n hx hi =
        scalar x c * SmoothCurve.germ S.cover a x hi ^ (n+2) := by
      apply Subtype.ext
      apply Filter.Germ.coe_eq.mpr
      change ∀ᶠ y in 𝓝ˢ ({x} : Set S.Surface),
        (S.germ.tower ha (n+1)).coord.e (S.wcoord a y) -
          (S.germ.tower ha n).coord.e (S.wcoord a y) = c * S.wcoord a y ^ (n+2)
      filter_upwards with y
      rw [S.germ.tower_step,add_sub_cancel_left]
    have hpow := Ideal.pow_mem_pow (germ_mem S.cover a x ⟨hx,hi⟩) (n+2)
    have he : S.inputAt hu ha (n+1) hx hi - S.inputAt hu ha n hx hi ∈
        ideal S.center x ^ (m+2) := by
      rw [e]
      exact Ideal.pow_le_pow_right (Nat.add_le_add_right h 2)
        (Ideal.mul_mem_left _ _ hpow)
    simpa only [sub_add_sub_cancel] using (ideal S.center x ^ (m+2)).add_mem he ih

theorem cancel_input (n : ℕ) (hx : x ∈ S.center) (hi : x ∈ (S.chart a).source)
    (z : Stalk x) (m : ℕ) :
    z * S.inputAt hu ha n hx hi ∈ ideal S.center x ^ (m+1) ↔ z ∈ ideal S.center x ^ m :=
  Ueda.Formal.mul_generator_mem_power_succ_iff _ _ ((S.stage hu ha n).generates a x
    ⟨hx,S.stage_domain hu ha n hx hi⟩) (cancel_germ S.thin _ _ _ _) z m

end Data

end
end ANNS.ChapterIV.Suspension
