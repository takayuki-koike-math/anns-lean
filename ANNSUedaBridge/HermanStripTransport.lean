module

public import ANNSUedaBridge.HermanStripShrink

/-! # ANNS III.3.11. Transport the conjugacy and right inverse identities off the real line. -/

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
variable {θ r R s t x y : ℝ} {V L : CircleDeg1Liftˣ} {F G : ℂ → ℂ}
  {z w : ℂ} {n m : ℕ}
variable {H J : ℂ → ℂ}

theorem BandLift.push (a : BandLift L H r) (p : 0 < R)
    (hol : DifferentiableOn ℂ F (strip R))
    (e : ∀ x : ℝ, F x = ((V:CircleDeg1Lift) x:ℂ))
    (c : ∀ x : ℝ, (V:CircleDeg1Lift) ((L:CircleDeg1Lift) x) = (L:CircleDeg1Lift) (x+θ)) :
    ∃ s : ℝ, 0 < s ∧ MapsTo H (band s) (strip R) ∧
      ∀ z ∈ band s, F (H z) = H (z+θ) := by
  obtain ⟨t,j,l,b⟩ := a.thinner p
  have sub := band_mono l
  have u : AnalyticOnNhd ℂ (F ∘ H) (band t) :=
    fun z hz => (hol.analyticAt ((strip_open _).mem_nhds (b hz))).comp (a.hol z (sub hz))
  have v : AnalyticOnNhd ℂ (fun z => H (z+θ)) (band t) := fun z hz =>
    (a.hol _ (sub (shifted hz θ))).comp (f:=fun w : ℂ => w+θ) (analyticAt_id.add analyticAt_const)
  refine ⟨t,j,b,fun _ hz => band_identity j.le u v ?_ hz⟩
  intro x
  rw [comp_apply,a.axis,e,c,← ofReal_add,a.axis]

theorem BandLift.back (a : BandLift L H r) (b : BandLift L⁻¹ J R) (p : 0 < s) :
    ∃ t : ℝ, 0 < t ∧ MapsTo J (band t) (band s) ∧
      ∀ z ∈ band t, H (J z) = z := by
  obtain ⟨u,j,l,d⟩ := b.thinner (lt_min a.pos p)
  have m (z : ℂ) (hz : z ∈ band u) : |(J z).im| < min r s := d hz
  have v : AnalyticOnNhd ℂ (H ∘ J) (band u) := fun z hz =>
    (a.hol _ ((m z hz).le.trans (min_le_left _ _))).comp (b.hol z (band_mono l hz))
  refine ⟨u,j,fun z hz => (m z hz).le.trans (min_le_right _ _),?_⟩
  have f (x : ℝ) : H (J x) = x := by rw [b.axis,a.axis,units_apply_inv_apply]
  exact fun _ hz => band_identity j.le v (show AnalyticOnNhd ℂ id (band u)
    from fun _ _ => analyticAt_id) f hz

end Herman
end
end ANNS.ChapterIII.Dynamics
