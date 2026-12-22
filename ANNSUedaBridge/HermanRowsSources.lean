module

public import ANNSUedaBridge.HermanRowsSeries
public import ANNSUedaBridge.CylinderCutBounds

/-! # ANNS III.3.11. Both coefficients are Fourier sources with a common mass bound. -/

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
open Renormalization Complex
open scoped ComplexConjugate
variable {A H M N r u v y x : ℝ} {z w a b c d : ℂ}
  {F G J U : ℂ → ℂ} {f g h : ℝ → ℂ}
structure Slopes (N : ℝ) : Prop where
  change : Profile N slopeCut
  value : Profile N valueCut

theorem some_slopes : ∃ N, Slopes N := by
  obtain ⟨N,a,b⟩ := cut_bounds
  exact ⟨N,a,b⟩

def barSeries (H : ℝ) (F : ℂ → ℂ) := rowSeries H slopeCut F
def dzSeries (H : ℝ) (F : ℂ → ℂ) := barSeries H F + rowSeries H valueCut (deriv F)
def rowMass (N M : ℝ) := 32*(4*N*(Real.exp 1*M))

theorem Slopes.sources (p : Slopes N) (s : 10 ≤ H) (d : DiskJet H M F) :
    Source 1 (rowMass N M) (barSeries H F) ∧
      Source 1 (rowMass N M) (dzSeries H F) := by
  have a := row_patch s p.change (d.smaller (show H-1 ≤ H by linarith))
  have b := row_patch s p.value d.derivative
  have i := a.source le_rfl
  have j := b.source le_rfl
  unfold rowMass
  exact ⟨i.weaken (by linarith [a.nonneg]),(i.add j).weaken (by linarith)⟩
end Herman
end
end ANNS.ChapterIII.Dynamics
