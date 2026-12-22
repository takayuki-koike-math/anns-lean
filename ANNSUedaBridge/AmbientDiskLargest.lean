module

public import ANNSUedaBridge.AmbientDiskAutomorphism

/-! # ANNS III.3.10. Maximality as inclusion in the ambient plane, independent of the representative. -/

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
/-- This largest domain is characterized by inclusion. -/
structure Largest (f : ℂ → ℂ) (μ : ℂ) (U : Set ℂ) (h : ℂ → ℂ) (R : ℝ≥0∞) : Prop
    extends Chart f μ U h R where
  contains : ∀ {g S}, Chart f μ U g S → region g S ⊆ region h R

theorem Ambient.inclusion (a : Ambient f μ U) (l : Linearizing f μ g)
    (t : HasFPowerSeriesAt g p 0) : Largest f μ U p.sum (extent f μ U) := by
  refine ⟨a.largest l t,?_⟩
  rintro h R w _ ⟨z,hz,rfl⟩
  exact ⟨z,eball_subset_eball w.le hz,(w.agrees a l t hz).symm⟩

theorem Largest.unique (w : Largest f μ U h R) (v : Largest f μ U g S) :
    region h R = region g S := Subset.antisymm (v.contains w.toChart) (w.contains v.toChart)

theorem Ambient.nonempty_iff (a : Ambient f μ U) :
    (∃ h R, Largest f μ U h R) ↔ ∃ h, Linearizing f μ h := by
  refine ⟨fun ⟨_,_,w⟩ => ⟨_,w.linear⟩,?_⟩
  rintro ⟨_,v⟩
  obtain ⟨_,t⟩ := v.analytic
  exact ⟨_,_,a.inclusion v t⟩
end SiegelDisc
end
end ANNS.ChapterIII.Dynamics
