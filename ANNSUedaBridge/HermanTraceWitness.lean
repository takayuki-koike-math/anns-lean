module

public import ANNSUedaBridge.HermanTraceLift

/-! # ANNS III.3.11. Lift a local failure to any fixed width and tolerance. -/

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
theorem RealObstruction.witness (h : RealObstruction θ) :
    ∃ V : CircleDeg1Liftˣ, (V:CircleDeg1Lift).translationNumber = θ ∧
      unitRotationNumber (unitCircleHomeomorph_positive V) = θ ∧
      Collar.RealAnalytic (unitCircleHomeomorph V) (unitCircleHomeomorph_positive V) ∧
      NoTrace V := by
  obtain ⟨V,s,t,e⟩ := h
  refine ⟨V,t,?_,s.analytic_circle,(s.noTrace_iff t).mpr e⟩
  rw [unitCircleHomeomorph_rotation,← t]
  rfl

theorem trace_witness (a : LocalObstruction θ) (p : 0 < r) (e : 0 < ε) :
    ∃ (V : CircleDeg1Liftˣ) (F : ℂ → ℂ), Wide V F θ r ∧
      (∀ z ∈ band r, ‖F z - (z+θ)‖ < ε) ∧
      unitRotationNumber (unitCircleHomeomorph_positive V) = θ ∧
      Collar.RealAnalytic (unitCircleHomeomorph V) (unitCircleHomeomorph_positive V) ∧
      NoTrace V ∧ ¬ RotationConjugate V θ := by
  obtain ⟨V,F,b,u,v,q,w⟩ := a.witness p e
  have s : SmoothPair V := ⟨u,v⟩
  refine ⟨V,F,b,q,?_,s.analytic_circle,(s.noTrace_iff b.number).mpr w,w⟩
  rw [unitCircleHomeomorph_rotation,← b.number]
  rfl
end Herman
end
end ANNS.ChapterIII.Dynamics
