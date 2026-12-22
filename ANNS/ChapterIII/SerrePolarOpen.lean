module

public import ANNS.ChapterIII.SerrePolarTranspose

/-! # ANNS III.2.132. Openness of the two transposed surjections. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.SupportDuality

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 6000
set_option synthInstance.maxHeartbeats 290000
open Set Function Filter Topology Bornology
open scoped Pointwise
variable {X Y : Type} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
    [IsTopologicalAddGroup X] [PolynormableSpace ℂ X]
    [AddCommGroup Y] [Module ℂ Y] [TopologicalSpace Y]
    [IsTopologicalAddGroup Y] [PolynormableSpace ℂ Y]
    (T : Y →ₗ[ℂ] StrongDual ℂ X) (S : X →ₗ[ℂ] StrongDual ℂ Y)
    (ev : ∀ x y, T y x = S x y)

omit [IsTopologicalAddGroup Y] [PolynormableSpace ℂ Y] in
include ev in
theorem open_of_polar_lifts (ht : LiftsPolars T) (s : Surjective S) : IsOpenMap S := by
  apply IsTopologicalAddGroup.isOpenMap_iff_nhds_zero.mpr
  intro V hV
  obtain ⟨p,a,h⟩ := (PolynormableSpace.hasBasis_zero_ball ℂ X).mem_iff.mp
    (show S ⁻¹' V ∈ 𝓝 0 from hV)
  obtain ⟨D,b,d⟩ := ht p a
  have w : ∀ᶠ f : StrongDual ℂ Y in 𝓝 0, MapsTo f D (Metric.ball 0 1) :=
    ContinuousLinearMap.eventually_nhds_zero_mapsTo b (Metric.ball_mem_nhds _ one_pos)
  filter_upwards [w] with f hf
  obtain ⟨x,rfl⟩ := s f
  apply h
  apply p.mem_ball_zero.mpr
  obtain ⟨g,hg,e⟩ := unitPolar_witness p a x
  obtain ⟨y,hy,rfl⟩ := d hg
  rw [← e,ev]
  simpa only [Metric.mem_ball,dist_zero_right] using hf hy

include ev in
theorem open_pair (ht : LiftsPolars T) (t : Surjective T) (s : Surjective S) :
    IsOpenMap T ∧ IsOpenMap S :=
  ⟨open_of_polar_lifts S T (fun y x => (ev x y).symm) (transpose_lifts T S ev ht s) t,
    open_of_polar_lifts T S ev ht s⟩

end ANNS.ChapterIII.SupportDuality
