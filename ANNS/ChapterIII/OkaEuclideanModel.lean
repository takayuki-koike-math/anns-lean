module

public import ANNS.ChapterIII.ReductionRegularSet
public import ANNS.ChapterIII.OkaSpaceAtlas

/-! # The ANNS Euclidean model is presented by its own coordinates -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1020000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.OkaSpace

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed Set Filter ComplexTangent
open Oka Oka.Grauert
open scoped Topology
variable {n : ℕ} {V : Opens (H n)} {R T : LocRingSpC}

abbrev euclidean (V : Opens (H n)) := example_2_31_i (example_2_3_domain V)
abbrev euclidean_reduced (V : Opens (H n)) := Components.manifold_reduced (example_2_3_domain V)
abbrev euclideanFunctions (V : Opens (H n)) :=
  ReducedFunctions.functions (euclidean V) (euclidean_reduced V)

theorem euclidean_presentation (V : Opens (H n)) :
    Stein.Presentation (euclideanFunctions V) (Subtype.val : V → H n) where
  embedding := V.isOpen.isOpenEmbedding_subtypeVal.isEmbedding
  analytic := by
    intro x
    refine ⟨0,fun _ _ ↦ 0,fun _ ↦ analyticAt_const,?_⟩
    filter_upwards [V.isOpen.mem_nhds x.property] with z hz
    exact ⟨fun _ _ ↦ rfl,fun _ ↦ ⟨⟨z,hz⟩,rfl⟩⟩
  pull := by
    intro W g hg
    let s : (ComplexGeometry.Atlas.domain V).Ring W :=
      ⟨fun x ↦ g x.val.val,(ComplexGeometry.Atlas.domain_section_iff _).mpr
        ⟨g,by rintro _ ⟨z,hz,rfl⟩; exact hg z hz,fun _ ↦ rfl⟩⟩
    exact ⟨s,fun x ↦ ComplexGeometry.Atlas.value s x⟩
  localRep := by
    intro x W hx s
    let t : (ComplexGeometry.Atlas.domain V).Ring W := s
    obtain ⟨g,hg,e⟩ := (ComplexGeometry.Atlas.domain_section_iff t.val).mp t.property
    refine ⟨g,hg x.val ⟨x,hx,rfl⟩,Eventually.of_forall fun z hz ↦ ?_⟩
    exact (ComplexGeometry.Atlas.value t ⟨z,hz⟩).trans (e ⟨z,hz⟩).symm

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.OkaSpace

