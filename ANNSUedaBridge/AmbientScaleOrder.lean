module

public import ANNSUedaBridge.AmbientScaleChart

/-! # ANNS III.3.10. Inclusion for arbitrary linearizing parameterizations. -/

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
namespace SiegelDisc
open Schroeder ANNS.ChapterIII.SmallCycles
open scoped ENNReal NNReal
variable {μ x y z : ℂ} {f g h k : ℂ → ℂ} {p q : Series} {U V : Set ℂ}
  {r s : ℝ} {R S : ℝ≥0∞} {n : ℕ}
  {b c : ℂ} {θ : ℝ}
open ANNS.ChapterIV.Suspension
/-- Radius after normalizing the chart derivative to 1. -/
def normalizedRadius (h : ℂ → ℂ) (R : ℝ≥0∞) := scaledRadius (deriv h 0) R

theorem Coordinate.subset_iff (w : Coordinate f μ U h R) (v : Coordinate f μ U g S)
    (a : Ambient f μ U) :
    region h R ⊆ region g S ↔ normalizedRadius h R ≤ normalizedRadius g S := by
  rw [← w.same_image,← v.same_image]
  exact w.normalize.subset_iff v.normalize a

theorem Coordinate.equal_iff (w : Coordinate f μ U h R) (v : Coordinate f μ U g S)
    (a : Ambient f μ U) :
    region h R = region g S ↔ normalizedRadius h R = normalizedRadius g S := by
  exact ⟨fun t => le_antisymm ((w.subset_iff v a).mp t.subset) ((v.subset_iff w a).mp t.symm.subset),
    fun t => Subset.antisymm ((w.subset_iff v a).mpr t.le) ((v.subset_iff w a).mpr t.ge)⟩

theorem Largest.arbitrary (w : Largest f μ U h R) (v : Coordinate f μ U g S) :
    region g S ⊆ region h R :=
  v.same_image ▸ w.contains v.normalize

theorem Coordinate.bound (w : Coordinate f μ U h R) :
    normalizedRadius h R ≤ extent f μ U := w.normalize.le
end SiegelDisc
end
end ANNS.ChapterIII.Dynamics
