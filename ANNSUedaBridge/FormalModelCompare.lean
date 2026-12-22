module

public import ANNSUedaBridge.FormalModelParameter

/-! # ANNS IV.7.4. Independence of both the chart and the higher approximations. -/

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
open Infinitesimal Ueda.Formal Ueda.Geometry
namespace Data
variable (S : Data) (hu : ‖S.μ‖ = 1) (ha : Aperiodic S.μ)
variable {n m : ℕ} {a b : ℂ} {x : S.Surface}
variable {p : S.center}

variable (hi : p.val ∈ (S.chart a).source) (hj : p.val ∈ (S.chart b).source)

include hu

/-- The two lifts act identically to the required order on *all* local functions. -/
theorem compare_model (h : m ≤ n) (s : Stalk (S.centerEquiv p).val) :
    (S.toModel (S.approx ha n) hj).pull s - (S.toModel (S.approx ha m) hi).pull s ∈
      ideal S.center p.val ^ (m+2) := by
  apply PointMap.compare _ _ (S.model.centerRetract _) (S.model.centerRetract_id _)
    ((S.toModel_base _ hj).trans (S.toModel_base _ hi).symm)
    (S.modelParam hi) (S.modelParam_span hi)
  rw [S.toModel_other hu ha hi hj,S.toModel_param hu ha hi]
  have ho : scalar p.val (S.factor (S.chart a p.val) (S.chart b p.val)) *
      S.inputAt hu ha n p.property hj - S.inputAt hu ha n p.property hi ∈
      ideal S.center p.val ^ (n+2) :=
    S.stage_order hu ha n a b p.val ⟨p.property,S.stage_domain hu ha n p.property hi,
      S.stage_domain hu ha n p.property hj⟩
  have hd := (ideal S.center p.val ^ (m+2)).add_mem
    (Ideal.pow_le_pow_right (Nat.add_le_add_right h 2) ho)
    (S.compatible_input hu ha h p.property hi)
  rwa [sub_add_sub_cancel] at hd

theorem compare_jet (h : m ≤ n)
    (s : PointRing (E := ℂ × ℂ) S.model.center m (S.centerEquiv p)) :
    (S.toModel (S.approx ha n) hj).jet m s =
    (S.toModel (S.approx ha m) hi).jet m s := by
  obtain ⟨u,rfl⟩ := Ideal.Quotient.mk_surjective s
  rw [PointMap.jet_mk,PointMap.jet_mk]
  exact Ideal.Quotient.eq.mpr (Ideal.pow_le_pow_right (Nat.le_succ _)
    (S.compare_model hu ha hi hj h u))

theorem independent_jet (n : ℕ) :
    S.localModelEquiv (S.approx ha n) hj n =
      S.localModelEquiv (S.approx ha n) hi n :=
  RingEquiv.ext (S.compare_jet hu ha hi hj le_rfl)

end Data

end
end ANNS.ChapterIV.Suspension
