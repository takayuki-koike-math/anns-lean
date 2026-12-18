module

public import ANNS.ChapterIII.ComponentReduction

/-! # ANNS III.2.45. Oka's analytic components in arbitrary, possibly nonreduced, ANNS spaces -/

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

abbrev functions (h : IsComplexSpace R) :=
  ReducedFunctions.functions (complex h) (reduced R)

theorem atlas (h : IsComplexSpace R) : Oka.Grauert.Atlas (functions h) :=
  ReducedFunctions.atlas (complex h) (reduced R)

theorem analytic (h : IsComplexSpace R) (ha : AnalyticSubset R E) :
    Oka.Stein.AnalyticSubset (functions h) (topology R ⁻¹' E) :=
  (Reduction.analytic_iff h).mpr ha

variable (h : IsComplexSpace R) (ha : AnalyticSubset R E)
include h ha

theorem locally_finite : LocallyFinite (fun Z : components R E ↦ Z.val) := by
  let := (complex h).hausdorff
  let := (complex h).countable
  let := remark_2_30 (complex h)
  have hf : LocallyFinite
      (fun Z : components (object R) (topology R ⁻¹' E) ↦ Z.val) :=
    Oka.Grauert.AnalyticSets.locally_finite (atlas h) (analytic h ha)
  have hl := (hf.comp_injective (index_injective h E)).preimage_continuous
    (topology R).symm.continuous
  have eq : (fun Z : components R E ↦ (topology R).symm ⁻¹' (topology R ⁻¹' Z.val)) =
      (fun Z : components R E ↦ Z.val) := by
    ext Z p
    simp
  exact eq ▸ (show LocallyFinite (fun Z : components R E ↦
    (topology R).symm ⁻¹' (topology R ⁻¹' Z.val)) from hl)

theorem cover : ⋃₀ components R E = E := by
  let := (complex h).hausdorff
  let := (complex h).countable
  let := remark_2_30 (complex h)
  have hc : ⋃₀ components (object R) (topology R ⁻¹' E) = topology R ⁻¹' E :=
    Oka.Grauert.AnalyticSets.cover (atlas h) (analytic h ha)
  refine Subset.antisymm (sUnion_subset fun _ hz ↦ hz.1.2.2) ?_
  intro p hp
  obtain ⟨y,rfl⟩ := (topology R).surjective p
  obtain ⟨Z,hZ,hy⟩ := mem_sUnion.mp (hc.ge hp)
  obtain ⟨Y,rfl⟩ := exists_preimage Z
  exact mem_sUnion.mpr ⟨Y,(component_preimage h).mp hZ,hy⟩

theorem bigger (hz : Z ∈ parts R E) : ∃ L ∈ components R E, Z ⊆ L := by
  let := (complex h).hausdorff
  let := (complex h).countable
  let := remark_2_30 (complex h)
  obtain ⟨S,hs,hi⟩ := Oka.Grauert.AnalyticSets.bigger (atlas h) (analytic h ha)
    (Z := topology R ⁻¹' Z) ((part_preimage h).mpr hz)
  obtain ⟨Y,rfl⟩ := exists_preimage S
  exact ⟨Y,(component_preimage h).mp hs,(incl_iff _ _).mp hi⟩

theorem uncovered (hz : Z ∈ components R E) :
    ∃ x ∈ Z, ∀ Y ∈ components R E, x ∈ Y → Y = Z := by
  let := (complex h).hausdorff
  let := (complex h).countable
  let := remark_2_30 (complex h)
  obtain ⟨p,hp,he⟩ := Oka.Grauert.AnalyticSets.uncovered (atlas h) (analytic h ha)
    (Z := topology R ⁻¹' Z) ((component_preimage h).mpr hz)
  refine ⟨topology R p,hp,fun Y hy hh ↦ ?_⟩
  have e := he (topology R ⁻¹' Y) ((component_preimage h).mpr hy) hh
  exact Subset.antisymm ((incl_iff _ _).mp e.le) ((incl_iff _ _).mp e.ge)

end Components

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
