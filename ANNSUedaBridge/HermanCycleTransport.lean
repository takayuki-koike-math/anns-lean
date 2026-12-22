module

public import ANNSUedaBridge.HermanCycleBase

/-! # ANNS III.3.11. In an analytic rotation chart there are no such loops near the axis. -/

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
theorem BandLift.linear_chart (a : BandLift V F R) (u : RotationConjugate V θ) :
    ∃ (L : CircleDeg1Liftˣ) (J : ℂ → ℂ) (s t : ℝ), BandLift L J s ∧
      0 < t ∧ t ≤ s ∧ ∀ z ∈ band t, J (F z) = J z + θ := by
  obtain ⟨L,_,b,c⟩ := u
  obtain ⟨s,J,j⟩ := exists_band (V:=L⁻¹) b
  obtain ⟨r,p,e,m⟩ := a.thinner j.pos
  let t := min r s
  have t₀ := lt_min p j.pos
  have h : AnalyticOnNhd ℂ (J ∘ F) (band t) := fun z hz =>
    (j.hol _ (show |(F z).im| < s from m (band_mono (min_le_left _ _) hz)).le).comp
      (a.hol z (band_mono ((min_le_left _ _).trans e) hz))
  have o : AnalyticOnNhd ℂ (fun z => J z+θ) (band t) := fun z hz =>
    (j.hol z (band_mono (min_le_right _ _) hz)).add analyticAt_const
  refine ⟨L⁻¹,J,s,t,j,t₀,min_le_right _ _,fun _ hz => band_identity t₀.le h o ?_ hz⟩
  intro x
  obtain ⟨y,rfl⟩ := (toOrderIso L).surjective x
  rw [coe_toOrderIso,comp_apply,a.axis,c,j.axis,j.axis,units_inv_apply_apply,
    units_inv_apply_apply,ofReal_add]
end Herman
end
end ANNS.ChapterIII.Dynamics
