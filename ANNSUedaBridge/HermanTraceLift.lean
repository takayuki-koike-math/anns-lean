module

public import ANNSUedaBridge.HermanTraceTraps
public import ANNSUedaBridge.ExteriorAnalytic

/-! # ANNS III.3.11. A surjective analytic semiconjugacy to the given map forces analytic linearization. -/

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
theorem BandLift.trace_conjugate (a : BandLift V F r) (p : Surjective ℓ)
    (c : ∀ z, unitCircleHomeomorph V (ℓ z) = ℓ (μ*z))
    (v : Welding.HolomorphicTrace ℓ) : RotationConjugate V (V:CircleDeg1Lift).translationNumber := by
  obtain ⟨_,t⟩ := a.traps_of_trace p c v
  exact t.conjugate

theorem BandLift.noTrace_iff (a : BandLift V F r) (n : (V:CircleDeg1Lift).translationNumber = θ) :
    NoTrace V ↔ ¬ RotationConjugate V θ := by
  refine ⟨fun t => t.not_conjugate θ,fun t _ _ p c v => ?_⟩
  apply t
  rw [← n]
  exact a.trace_conjugate p c v

theorem SmoothPair.noTrace_iff (a : SmoothPair V) (n : (V:CircleDeg1Lift).translationNumber = θ) :
    NoTrace V ↔ ¬ RotationConjugate V θ := by
  obtain ⟨_,_,k⟩ := exists_band a.1
  exact k.noTrace_iff n
end Herman
end
end ANNS.ChapterIII.Dynamics
