module

public import ANNSUedaBridge.HermanTraceCollar

/-! # ANNS III.3.11. Transfer of neighborhoods through the exponential covering. -/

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
theorem strip_collar (p : 0 < r) (z : Circle) : CircleKAM.turn '' strip r ∈ 𝓝 (z:ℂ) := by
  obtain ⟨x,rfl⟩ := all_points z
  change CircleKAM.turn '' strip r ∈ 𝓝 ((Circle.exp (2*Real.pi*x)):ℂ)
  rw [← circle,← (turn_hol x).hasStrictDerivAt.map_nhds_eq (turn_deriv _)]
  exact image_mem_map ((strip_open _).mem_nhds (strip_axis p x))

theorem turn_strip_mem (p : CircleKAM.turn z ∈ CircleKAM.turn '' strip r) : z ∈ strip r := by
  obtain ⟨w,h,e⟩ := p
  obtain ⟨n,f⟩ := turn_equal e.symm
  rw [f]
  simpa [strip] using h

theorem turn_neighborhood (p : ∀ z : Circle, S ∈ 𝓝 (z:ℂ)) :
    ∃ r : ℝ, 0 < r ∧ MapsTo CircleKAM.turn (band r) S := by
  have e (x : ℝ) : ∀ᶠ z in 𝓝 (x:ℂ), CircleKAM.turn z ∈ S :=
    (turn_hol _).continuousAt (by rw [circle];exact p _)
  exact periodic_strip e (by intro z h n; rwa [turn_int])
end Herman
end
end ANNS.ChapterIII.Dynamics
