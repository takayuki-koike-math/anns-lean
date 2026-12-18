module

public import ANNS.ChapterIII.DivisorBundleRead
public import ANNS.ChapterIII.StructureAtlasIso
public import ANNS.ChapterII.FramePullbackRank

/-! # ANNS III.2.65. The line bundle on a complex manifold specified by its ringed space -/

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

namespace Twist

variable {D E : Divisor R} {f g : (M R U)ˣ} {s t : M R U}

open HolBundle Descent

variable {X : Type} [TopologicalSpace X] {A : ComplexGeometry.Atlas X}

abbrev reconstruction (h : IsComplexManifold R) := Reconstruction.iso h.chart.patches

abbrev atlasOf (h : IsComplexManifold R) : ComplexGeometry.Atlas R.space :=
  induced h.chart.patches

abbrev source (h : IsComplexManifold R) :
    (atlasOf h).object.space.toRingedSpace ⟶ R.space.toRingedSpace :=
  (reconstruction h).hom.val.toShHom

def geometric (h : IsComplexManifold R) (D : Divisor R) : Object (atlasOf h) 1 :=
  Gluing.ofFrames (FramePullback.frames (source h) (frames D))

def geometric_sections (h : IsComplexManifold R) (D : Divisor R) :
    (Modules.inverse (source h)).obj (sheaf D) ≅ (geometric h D).sheaf :=
  Gluing.recover (FramePullback.frames (source h) (frames D))

theorem reconstruction_base (h : IsComplexManifold R) :
    (reconstruction h).hom.val.base = 𝟙 R.space.toTopCat := rfl

abbrev line (h : IsComplexManifold R) (L : Weil.Divisor R) := geometric h (ofWeil h L)

theorem proposition_2_65 (h : IsComplexManifold R) (L : Weil.Divisor R) :
    Modules.Invertible (sheaf (ofWeil h L)) ∧
    Nonempty ((Modules.inverse (source h)).obj (sheaf (ofWeil h L)) ≅ (line h L).sheaf) ∧
    (Effective (ofWeil h L) ↔ Weil.Effective L) ∧
    (Weil.Effective L → ∃ hD : Effective (ofWeil h L),
      Principal.zeroDivisor h (ne_of_regular (zero_regular hD)) = L) :=
  ⟨rank _,⟨geometric_sections h _⟩,by rw [effective_compare h,toWeil_ofWeil],zero_ofWeil h L⟩


end Twist

end Cartier

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
