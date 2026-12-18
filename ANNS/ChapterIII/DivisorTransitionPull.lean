module

public import ANNS.ChapterIII.DivisorCrossProducts

/-! # ANNS III.2.70. Compatibility of the transition functions with pullback on arbitrary admissible refinements -/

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

open Twist

variable {a b : Sections R.space U} {c d : Sections R.space V}
    {ha : Regular R a} {hb : Regular R b} {hc : Regular R c} {hd : Regular R d}

variable {Z' L : Opens T.space}

theorem read_cut (φ : T ⟶ R) (i : Z ≤ pre φ U) (r : W ≤ U)
    (l : L ≤ Z) (m : L ≤ pre φ W) (s : Sections R.space U) :
    read φ m (cut r s) = cut l (read φ i s) := by
  apply TopCat.Presheaf.section_ext T.space.sheaf L
  intro y hy
  change germAt T hy _ = germAt T hy _
  rw [germ_read,germ_cut,germ_cut,germ_read]

theorem IsPull.change (H : IsPull φ D F) (A : Defines D (liftUnit ha / liftUnit hb))
    (B : Defines D (liftUnit hc / liftUnit hd))
    (i : Z ≤ pre φ U) (j : Z' ≤ pre φ V)
    (a' : Regular T (read φ i a)) (b' : Regular T (read φ i b))
    (c' : Regular T (read φ j c)) (d' : Regular T (read φ j d))
    (r : W ≤ U) (s : W ≤ V) (l : L ≤ Z) (k : L ≤ Z') (m : L ≤ pre φ W) :
    (Eqn.change (H.fraction A i a' b') (H.fraction B j c' d') l k).val =
      read φ m (Eqn.change A B r s).val := by
  apply cross_unique
  have he := congrArg (read φ m) (cross A B r s)
  rw [map_mul,map_mul,map_mul,read_cut φ j s k m,read_cut φ i r l m,
    read_cut φ i r l m,read_cut φ j s k m] at he
  exact he

end Pullback

end Cartier

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
