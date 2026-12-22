module

public import ANNS.ChapterIII.CurveChangeFiber
public import ANNS.ChapterIII.IntersectionSource

/-! # ANNS III.2.142. Existence of comparison limits over every singular point -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 220000

open Set Filter Function
open scoped Topology Classical
namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Intersection.CurveChange

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent
open ANNS.ChapterII.SheafModules
open OrderedCech OrderedCech.Comparison
attribute [local instance] OrderedCech.has_ext
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5400
open Descent
variable {R : LocRingSpC}

open Integration CurveIndex
variable {T S : LocRingSpC} {Z : Set R.space}

open Atlas
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {A : ComplexGeometry.Atlas X} {B : ComplexGeometry.Atlas Y}
    (a : A.Pure 1) (x : X) {y : X}

open Reduction
variable (s u : Source R Z)
    (b : s.smooth.chart.atlas.Pure 1) (d : u.smooth.chart.atlas.Pure 1)
    [Nonempty (regularPart R Z)]

omit [Nonempty (regularPart R Z)] in
include b in
theorem isolated_fiber (z : s.domain.space) :
    ∀ᶠ y in 𝓝 z,s.project y = s.project z → y = z := by
  have he := good_punctured s b z
  rw [eventually_nhdsWithin_iff] at he
  filter_upwards [he] with y hy h
  by_contra hn
  have hg := hy hn
  have hz := s.good_iff.mpr (h ▸ s.good_iff.mp hg)
  have ht : (⟨y,hg⟩ : s.good) = ⟨z,hz⟩ := s.good_embedding.injective h
  exact hn (congrArg Subtype.val ht)

theorem projects {z : s.domain.space} (hz : z ∈ s.good) :
    u.project (s.change u z) = s.project z := by
  rw [s.change_apply u ⟨z,hz⟩,u.project_lift]
  rfl

include b d in
theorem comparison_limit [T2Space R.space] [CompactSpace u.domain.space] (z : s.domain.space) :
    ∃ t : u.domain.space, u.project t = s.project z ∧
      Tendsto (s.change u) (𝓝[≠] z) (𝓝 t) := by
  let _ := u.smooth.hausdorff
  let _ : NeBot (𝓝[≠] z) := (disk_symm_punctured b z).neBot
  have he : ∀ᶠ y in 𝓝[≠] z,y ∈ s.good := good_punctured s b z
  have ht : Tendsto (u.project ∘ s.change u) (𝓝[≠] z) (𝓝 (s.project z)) :=
    s.proper.continuous.continuousAt.continuousWithinAt.congr'
      (he.mono fun _ hy => (projects s u hy).symm)
  obtain ⟨t,hq⟩ := exists_clusterPt_of_compactSpace (map (s.change u) (𝓝[≠] z))
  have ha := cluster_projection z u.proper.continuous ht (q:=t) hq
  refine ⟨t,ha,fiber_limit b z u.proper.continuous ht ?_ hq ?_⟩
  · exact he.mono fun _ hy => (s.change_regular u hy).1
  rw [← ha]
  exact isolated_fiber u d t

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Intersection.CurveChange