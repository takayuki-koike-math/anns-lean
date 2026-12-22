module

public import ANNSUedaBridge.HermanTraceSharp

/-! # ANNS III.3.11. The global property is unchanged if one only asks for an analytic factor. -/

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
def HasTrace (g : Circle ≃ₜ Circle) : Prop :=
  ∃ (μ : Circle) (ℓ : Circle → Circle), Surjective ℓ ∧
    (∀ z, g (ℓ z) = ℓ (μ*z)) ∧ Welding.HolomorphicTrace ℓ

theorem noTrace_iff_hasTrace : NoTrace V ↔ ¬ HasTrace (unitCircleHomeomorph V) := by
  constructor
  · rintro h ⟨μ,ℓ,p,c,v⟩
    exact h μ ℓ p c v
  exact fun h μ ℓ p c v => h ⟨μ,ℓ,p,c,v⟩

theorem hasTrace_iff (a : SmoothPair V) (n : (V:CircleDeg1Lift).translationNumber = θ) :
    HasTrace (unitCircleHomeomorph V) ↔ RotationConjugate V θ := by
  rw [← not_iff_not,← noTrace_iff_hasTrace,a.noTrace_iff n]

theorem analytic_trace_iff {o : PreservesUnitOrientation g}
    (a : Collar.RealAnalytic g o) (n : unitRotationNumber o = θ) :
    HasTrace g ↔ AnalyticRotation g θ := by
  obtain ⟨V,v,p⟩ := lift_at_angle o n
  have e : unitCircleHomeomorph V = g := by
    ext1 z
    obtain ⟨x,rfl⟩ := all_points z
    rw [point_map,p]
  rw [← e,hasTrace_iff (smooth_of_lift a p) v]
  refine ⟨fun c => circle_rotation c (point_map _),fun c => ?_⟩
  rw [← v]
  exact c.lift (point_map V)
end Herman
end
end ANNS.ChapterIII.Dynamics
