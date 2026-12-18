module

public import ANNS.ChapterIII.WeilTotalTransform
public import ANNS.ChapterIII.ModificationComplement

/-! # ANNS III.2.70. Compatibility of the total transform with open restrictions and the common complement. -/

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

namespace Modification

open LocRingSpC

attribute [local instance] OpenLift.incl_open

variable {S L : LocRingSpC} {φ : T ⟶ R} {ψ : S ⟶ T}

open Components Dimension

open Cartier Cartier.Pullback

variable {h : IsComplexManifold R} {k : IsComplexManifold T}

open Principal

theorem pair_pull (i : T ⟶ R) [LocallyRingedSpace.IsOpenImmersion i.val]
    (k : IsComplexManifold T) (P : Cartier.Pair R) :
    IsPull i P.divisor (pullPair i k P).divisor := by
  intro y
  rw [← P.presents,← (pullPair i k P).presents,Pair.classAt,Pair.classAt]
  exact (Carries.of_positive (φ := sharp i y) (P.regNum _) ((pullPair i k P).regNum y)).div
    (Carries.of_positive (P.regDen _) ((pullPair i k P).regDen y))

theorem transform_open (i : T ⟶ R) [LocallyRingedSpace.IsOpenImmersion i.val]
    (h : IsComplexManifold R) (k : IsComplexManifold T) (L : Weil.Divisor R) :
    transform h k (full_open i) L = Weil.restrict i (example_2_31_i k) L := by
  obtain ⟨D,rfl⟩ : ∃ D, toWeil h D = L := ⟨_,toWeil_ofWeil h L⟩
  obtain ⟨P,hp,_⟩ := decompose h D
  obtain rfl := (Pair.presents_iff.mp hp).symm
  have he := (isTotal (example_2_31_i h) (example_2_31_i k) (full_open i) _).unique (pair_pull i k P)
  rw [transform_cartier,he,(pullPair i k P).presents.toWeil_eq k,P.presents.toWeil_eq h,restrict_pair]

theorem transform_compare (h : IsComplexManifold R) (k : IsComplexManifold T)
    (l : IsComplexManifold S) (u : Full φ) (i : S ⟶ T)
    [LocallyRingedSpace.IsOpenImmersion i.val] [LocallyRingedSpace.IsOpenImmersion (i ≫ φ).val]
    (L : Weil.Divisor R) :
    Weil.restrict i (example_2_31_i l) (transform h k u L) =
      Weil.restrict (i ≫ φ) (example_2_31_i l) L := by
  rw [← transform_open i k l,← transform_open (i ≫ φ) h l,← transform_comp]

end Modification

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
