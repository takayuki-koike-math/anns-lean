module

public import ANNS.ChapterIII.BasedGermMap
public import ANNS.ChapterIII.SmoothOpenAtlas

/-! # ANNS III.2.68. Stalk surjectivity through composition, restriction and a local holomorphic retraction -/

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

namespace Cartier

open LocalEquation Fractions
open scoped nonZeroDivisors

namespace Puncture

open Dimension
open scoped ENat

open Cartier.Pullback

variable {S : LocRingSpC} {f : R ⟶ T} {g : T ⟶ S}

theorem id_surj (p : R.space) : Function.Surjective (sharp (𝟙 R) p) := by
  intro a
  obtain ⟨U,hu,s,rfl⟩ := R.space.presheaf.exists_germ_eq a
  exact ⟨germAt R hu s,sharp_germ (φ := 𝟙 R) p (U := U) hu s⟩

theorem right_surj (p : R.space)
    (he : Function.Surjective (sharp (f ≫ g) p)) :
    Function.Surjective (sharp f p) := by
  rw [sharp_comp] at he
  exact Function.Surjective.of_comp he

theorem left_surj (p : R.space)
    (hi : Function.Injective (sharp f p))
    (he : Function.Surjective (sharp (f ≫ g) p)) :
    Function.Surjective (sharp g (f.val.base p)) := by
  rw [sharp_comp] at he
  intro a
  obtain ⟨b,hb⟩ := he (sharp f p a)
  exact ⟨b,hi hb⟩

theorem comp_surj (p : R.space)
    (hf : Function.Surjective (sharp f p))
    (hg : Function.Surjective (sharp g (f.val.base p))) :
    Function.Surjective (sharp (f ≫ g) p) := by
  rw [sharp_comp]
  exact hf.comp hg

theorem section_surj {s : T ⟶ R} (h : f ≫ s = 𝟙 R) (p : R.space) :
    Function.Surjective (sharp f p) :=
  right_surj (g := s) p (by rw [h]; exact id_surj p)

end Puncture

end Cartier

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
