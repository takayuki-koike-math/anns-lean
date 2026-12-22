module

public import ANNSUedaBridge.HermanTraceGlobal

/-! # ANNS III.3.11. Equivalence of the two global criteria and a direct stability test. -/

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
theorem global_trace_iff : GloballyLinearizable θ ↔
    ∀ (g : Circle ≃ₜ Circle) (o : PreservesUnitOrientation g),
      Collar.RealAnalytic g o → unitRotationNumber o = θ → HasTrace g := by
  exact ⟨fun b g o a n => (analytic_trace_iff a n).mpr (b g o a n),
    fun b g o a n => (analytic_trace_iff a n).mp (b g o a n)⟩

theorem trace_stability (a : BandLift V F r) :
    HasTrace (unitCircleHomeomorph V) ↔ ∃ t, Traps V F t r := by
  rw [← not_iff_not,← noTrace_iff_hasTrace,a.noTrace_iff rfl,
    trapping_iff a.pos a.diff a.axis]

open Renormalization

theorem global_at_tail (h : Irrational θ) (n : ℕ) (p : GloballyLinearizable θ) :
    GloballyLinearizable (alpha θ n) := by
  rw [global_iff_not_obstruction]
  exact fun q => p.not_obstruction (q.tail h)
end Herman
end
end ANNS.ChapterIII.Dynamics
