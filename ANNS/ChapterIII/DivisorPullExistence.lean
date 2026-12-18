module

public import ANNS.ChapterIII.DivisorPullTest

/-! # ANNS III.2.70. Gluing the pullback and independence of permitted presentations -/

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

namespace Pullback

variable {D E : Divisor R} {φ : T ⟶ R} {F G : Divisor T} {y : T.space} {Z : Opens T.space}

theorem iff_presented (h : IsComplexSpace R) (k : IsComplexSpace T) :
    CanPull φ D ↔ ∀ y, Presentation φ D y := by
  refine ⟨presentation h k,fun H y ↦ ?_⟩
  obtain ⟨_,_,_,_,_,hd,_,hy,i,a,b⟩ := H y
  exact ⟨_,carries_pair hd i a b ⟨y,hy⟩⟩

theorem IsPull.unique (a : IsPull φ D F) (b : IsPull φ D G) : F = G :=
  Cartier.ext (fun y ↦ (a y).unique (b y))

theorem definition_2_70 (h : IsComplexSpace R) (k : IsComplexSpace T) (H : CanPull φ D) :
    ∃! F : Divisor T, IsPull φ D F := by
  have hh := presentation h k H
  choose v hv using H
  have hs : (fun p : (⊤ : Opens T.space) ↦ v p.val) ∈ group T ⊤ := by
    intro p
    obtain ⟨U,s,t,hs,ht,hd,Z,hz,i,a,b⟩ := hh p.val
    exact ⟨Z,hz,homOfLE le_top,liftUnit a / liftUnit b,
      fun q ↦ (carries_pair hd i a b q).unique (hv q.val)⟩
  exact ⟨⟨_,hs⟩,hv,fun _ hG ↦ IsPull.unique hG hv⟩

def pull (h : IsComplexSpace R) (k : IsComplexSpace T) (H : CanPull φ D) : Divisor T :=
  (definition_2_70 h k H).choose

theorem isPull (h : IsComplexSpace R) (k : IsComplexSpace T) (H : CanPull φ D) :
    IsPull φ D (pull h k H) := (definition_2_70 h k H).choose_spec.1

theorem IsPull.canPull (a : IsPull φ D F) : CanPull φ D := fun y ↦ ⟨_,a y⟩

theorem IsPull.fraction {s t : Sections R.space U} {hs : Regular R s} {ht : Regular R t}
    (H : IsPull φ D F) (hd : Defines D (liftUnit hs / liftUnit ht))
    (i : Z ≤ pre φ U) (a : Regular T (read φ i s)) (b : Regular T (read φ i t)) :
    Defines F (liftUnit a / liftUnit b) :=
  defines_iff.mpr fun p ↦ (carries_pair hd i a b p).unique (H p.val)

end Pullback

end Cartier

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
