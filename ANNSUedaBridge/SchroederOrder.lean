module

public import ANNSUedaBridge.SchroederTower

/-! # ANNS IV.7.3. From a single tower to infinite Ueda type. -/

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
open ANNS.ChapterIII.SmallCycles
namespace Germ
variable (G : Germ) (ha : Aperiodic G.multiplier)

theorem compatible {m n : ℕ} (h : m ≤ n) :
    ∃ H, Jet.Contact (G.tower ha n).coord.e (G.tower ha m).coord.e (m+2) H := by
  induction h with
  | refl => exact ⟨fun _ => 0,analyticAt_const,by simp⟩
  | @step n h ih =>
    change m ≤ n at h
    obtain ⟨H,hH,he⟩ := ih
    let c := (G.tower ha n).correction
    refine ⟨fun w => H w + c * w^(n-m),hH.add (analyticAt_const.mul (analyticAt_id.pow _)),?_⟩
    filter_upwards [he] with w hw
    rw [G.tower_step,show w^(n+2) = w^(m+2) * w^(n-m) by rw [← pow_add];congr 1;omega]
    dsimp [c]
    linear_combination hw

end Germ
open ANNS.ChapterIII.SmallCycles SmoothCurve
namespace Data
variable (S : Data) (hu : ‖S.μ‖ = 1) (ha : Aperiodic S.μ)
variable {n m : ℕ} {a b : ℂ} {x : S.Surface}

abbrev approx (ha : Aperiodic S.μ) (n : ℕ) := (S.germ.tower ha n).coord

abbrev stage (hu : ‖S.μ‖ = 1) (ha : Aperiodic S.μ) (n : ℕ) :=
  S.inputSystem (S.approx ha n) hu

theorem stage_order (n : ℕ) : (S.stage hu ha n).Order (n+1) :=
  S.input_order _ hu (S.germ.tower ha n).contact

theorem infinite_of_aperiodic (hu : ‖S.μ‖ = 1) (ha : Aperiodic S.μ) :
    InfiniteType S.center :=
  fun n => (S.stage_order hu ha n).attains.exists_order

theorem stage_domain (n : ℕ) (hx : x ∈ S.center) (hi : x ∈ (S.chart a).source) :
    x ∈ (S.stage hu ha n).domain a := S.input_near _ hi hx

end Data

end
end ANNS.ChapterIV.Suspension
