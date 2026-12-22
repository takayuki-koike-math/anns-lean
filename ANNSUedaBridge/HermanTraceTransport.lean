module

public import ANNSUedaBridge.HermanTraceTurn

/-! # ANNS III.3.11. An analytic extension of a circle map agrees with the lift in a strip. -/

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
variable {θ D s t u r R ε : ℝ} {V W : CircleDeg1Liftˣ} {F G H J : ℂ → ℂ}
  {z w : ℂ} {x : ℝ} {g : Circle ≃ₜ Circle} {μ : Circle} {ℓ : Circle → Circle} {S : Set ℂ}
theorem BandLift.exp_agrees (a : BandLift V F r)
    (e : Collar.Extends (unitCircleHomeomorph V) G) :
    ∃ s : ℝ, 0 < s ∧ s ≤ r ∧ ∀ z ∈ band s, CircleKAM.turn (F z) = G (CircleKAM.turn z) := by
  have j (x : ℝ) : ∀ᶠ z in 𝓝 (x:ℂ), AnalyticAt ℂ G (CircleKAM.turn z) := by
    have k : AnalyticAt ℂ G (CircleKAM.turn x) := by rw [circle];exact e.hol _
    exact (turn_hol x).continuousAt.tendsto.eventually k.eventually_analyticAt
  obtain ⟨t,p,b⟩ := periodic_strip j (by intro z h n; rwa [turn_int])
  let s := min t r
  have u : 0 < s := lt_min p a.pos
  have v : AnalyticOnNhd ℂ (CircleKAM.turn ∘ F) (band s) :=
    fun z hz => (turn_hol _).comp (a.hol _ (band_mono (min_le_right _ _) hz))
  have l : AnalyticOnNhd ℂ (G ∘ CircleKAM.turn) (band s) :=
    fun z hz => (b _ (band_mono (min_le_left _ _) hz)).comp (turn_hol _)
  refine ⟨s,u,min_le_right _ _,fun _ hz => band_identity u.le v l ?_ hz⟩
  intro x
  rw [comp_apply,comp_apply,a.axis,circle,circle,e.agrees]
  exact congrArg (fun z : Circle => (z:ℂ)) (point_map V x).symm
end Herman
end
end ANNS.ChapterIII.Dynamics
