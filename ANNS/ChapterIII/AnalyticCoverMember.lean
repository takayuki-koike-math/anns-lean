module

public import ANNS.ChapterIII.GlobalAnalyticIdentity

/-! # ANNS III.2.45. Oka's containment lemma for a locally finite analytic cover, after reduction -/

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

theorem Irreducible.member (hi : Irreducible R E) (h : IsComplexSpace R)
    (ha : AnalyticSubset R E) {ι : Type} {F : ι → Set R.space} (hf : LocallyFinite F)
    (ht : ∀ i, AnalyticSubset R (F i)) (he : E ⊆ ⋃ i, F i) :
    ∃ i, E ⊆ F i := by
  let := (complex h).hausdorff
  let := (complex h).countable
  let := remark_2_30 (complex h)
  let G (i : ι) := topology R ⁻¹' F i
  have hl : LocallyFinite G := hf.preimage_continuous (topology R).continuous
  have hu : topology R ⁻¹' E ⊆ ⋃₀ range G := by
    rw [sUnion_range]
    intro z hz
    obtain ⟨i,hi⟩ := mem_iUnion.mp (he hz)
    exact mem_iUnion.mpr ⟨i,hi⟩
  have han : ∀ Z ∈ range G, Oka.Stein.AnalyticSubset (functions h) Z := by
    rintro _ ⟨i,rfl⟩
    exact analytic h (ht i)
  obtain ⟨_,⟨i,rfl⟩,hi'⟩ := Oka.Grauert.AnalyticSets.Irreducible.member (atlas h) (analytic h ha)
    ((irreducible_preimage h).mpr hi) hl.on_range han hu
  exact ⟨i,(incl_iff _ _).mp hi'⟩

end Components

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
