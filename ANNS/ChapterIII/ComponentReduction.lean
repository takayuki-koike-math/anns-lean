module

public import ANNS.ChapterIII.IrreducibleSubsets

/-! # ANNS III.2.45. Order comparison of analytic components with the reduction -/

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

namespace Components

open Reduction

variable {E F Z : Set R.space} {p : R.space}

theorem incl_iff (A B : Set R.space) :
    topology R ⁻¹' A ⊆ topology R ⁻¹' B ↔ A ⊆ B :=
  preimage_subset_preimage_iff (fun y _ ↦ (topology R).surjective y)

theorem exists_preimage (Z : Set (object R).space) : ∃ S, topology R ⁻¹' S = Z :=
  ⟨topology R '' Z,preimage_image_eq _ (topology R).injective⟩

theorem part_preimage (h : IsComplexSpace R) :
    topology R ⁻¹' Z ∈ parts (object R) (topology R ⁻¹' E) ↔ Z ∈ parts R E := by
  exact and_congr (Reduction.analytic_iff h)
    (and_congr (irreducible_preimage h) (incl_iff Z E))

theorem component_preimage (h : IsComplexSpace R) :
    topology R ⁻¹' Z ∈ components (object R) (topology R ⁻¹' E) ↔ Z ∈ components R E := by
  constructor
  · rintro ⟨hz,hm⟩
    exact ⟨(part_preimage h).mp hz,fun Y hy hi ↦ (incl_iff Y Z).mp
      (hm ((part_preimage h).mpr hy) ((incl_iff Z Y).mpr hi))⟩
  rintro ⟨hz,hm⟩
  refine ⟨(part_preimage h).mpr hz,?_⟩
  intro S
  obtain ⟨Y,rfl⟩ := exists_preimage S
  exact fun hy hi ↦ (incl_iff Y Z).mpr (hm ((part_preimage h).mp hy) ((incl_iff Z Y).mp hi))

def index (h : IsComplexSpace R) (E : Set R.space) :
    components R E → components (object R) (topology R ⁻¹' E) :=
  fun Z ↦ ⟨_,(component_preimage h).mpr Z.property⟩

theorem index_injective (h : IsComplexSpace R) (E : Set R.space) :
    Function.Injective (index h E) := by
  intro A B he
  have hem : topology R ⁻¹' A.val = topology R ⁻¹' B.val := congrArg Subtype.val he
  exact Subtype.ext (Subset.antisymm ((incl_iff _ _).mp hem.le) ((incl_iff _ _).mp hem.ge))

theorem index_surjective (h : IsComplexSpace R) (E : Set R.space) :
    Function.Surjective (index h E) := by
  rintro ⟨Z,hz⟩
  obtain ⟨Y,rfl⟩ := exists_preimage Z
  exact ⟨⟨Y,(component_preimage h).mp hz⟩,rfl⟩

end Components

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
