module

public import ANNS.ChapterIII.MixedSingularity
public import ANNS.ChapterIII.SmoothAnalyticGerm

/-! # ANNS III.2.49. The two distinct smooth germs of the plane and the transverse line -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical
open Coherence ANNS.ChapterII.SheafModules

variable {R T : LocRingSpC} {x : R.space} {U V W : Opens R.space} {n m k : ℕ}

namespace AnalyticGeometry

open QuotientCoherence (germAt germAt_res)

variable {A B : Set R.space} {D : Opens (H n)}

open LocalCoordinates

namespace Dimension

open Branches
open scoped ENat

namespace Mixed

open Atlas

open SmoothLocus

theorem plane_at : At ambient.object plane (0 : H 3) 2 := by
  unfold At
  rw [atlas_vanishing]
  exact ⟨⟨(0 : H 3),(vanishing_support plane_smooth.analytic).ge rfl⟩,rfl,
    pure_closed plane_smooth planeFrame _⟩

theorem axis_at : At ambient.object axis (0 : H 3) 1 := by
  unfold At
  rw [atlas_vanishing]
  exact ⟨⟨(0 : H 3),(vanishing_support axis_smooth.analytic).ge ⟨rfl,rfl⟩⟩,rfl,
    pure_closed axis_smooth axisFrame _⟩

def germ (E : Set (H 3)) := setGerm ambient.object (0 : H 3) E

theorem plane_irreducible : Irreducible ambient.object (0 : H 3) (germ plane) :=
  plane_at.irreducible (example_2_31_i ambient.manifold)
    (analytic_germ ((AnalyticGeometry.atlas_iff _).mpr plane_smooth.analytic) _)

theorem axis_irreducible : Irreducible ambient.object (0 : H 3) (germ axis) :=
  axis_at.irreducible (example_2_31_i ambient.manifold)
    (analytic_germ ((AnalyticGeometry.atlas_iff _).mpr axis_smooth.analytic) _)

theorem plane_not_le : ¬ germ plane ≤ germ axis := by
  intro h
  have he := germ_mono _ h
  unfold germ at he
  rw [plane_at.dimension,axis_at.dimension] at he
  norm_num at he

theorem axis_not_le : ¬ germ axis ≤ germ plane := by
  intro h
  have ht : Tendsto (fun z : ℂ ↦ (onLine z).val) (𝓝 0) (𝓝 (0 : H 3)) := by
    have h' := continuous_subtypeVal.comp (show Continuous (fun z : ℂ ↦ onLine z) from
      line_continuous)
    simpa only [Function.comp_apply,line_zero] using! (h'.continuousAt (x := 0)).tendsto
  have hn : ∀ᶠ z in 𝓝[≠] (0:ℂ), z ≠ 0 := self_mem_nhdsWithin
  obtain ⟨z,hz,hz'⟩ := (hn.and ((ht.eventually (set_le.mp h)).filter_mono
    nhdsWithin_le_nhds)).exists
  have he : (onLine z).val 2 = 0 := hz' (show (onLine z).val ∈ axis from ⟨rfl,rfl⟩)
  exact hz (by simpa [onLine] using he)

end Mixed

end Dimension

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
