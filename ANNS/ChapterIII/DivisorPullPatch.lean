module

public import ANNS.ChapterIII.PullDivisorFrame

/-! # ANNS III.2.70. A common family of frames for the inverse-image line and the line of the pulled divisor -/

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

open Twist RankDescent Descent.Frame

structure Patch (φ : T ⟶ R) (D : Divisor R) where
  target : Opens R.space
  a : Sections R.space target
  b : Sections R.space target
  ha : Regular R a
  hb : Regular R b
  defines : Defines D (liftUnit ha / liftUnit hb)
  source : Opens T.space
  le : source ≤ pre φ target
  numerator : Regular T (read φ le a)
  denominator : Regular T (read φ le b)

namespace Patch

theorem cover (h : IsComplexSpace R) (k : IsComplexSpace T) (H : CanPull φ D) :
    iSup (source (φ := φ) (D := D)) = ⊤ := by
  refine top_unique fun p _ ↦ Opens.mem_iSup.mpr ?_
  obtain ⟨U,a,b,ha,hb,he,S,hp,i,l,m⟩ := presentation h k H p
  exact ⟨⟨U,a,b,ha,hb,he,S,i,l,m⟩,hp⟩

variable (H : IsPull φ D F) (p q : Patch φ D)

def oldFrame : Descent.Frame (inverseLine φ D) (pre φ p.target) :=
  preFrame φ p.defines

include H in
theorem equation : Defines F (liftUnit p.numerator / liftUnit p.denominator) :=
  H.fraction p.defines p.le p.numerator p.denominator

def newFrame : Descent.Frame (Twist.sheaf F) p.source :=
  (chart (equation H p)).lineFrame

theorem matching :
    FrameMatching.Match (le (φ := φ) (D := D)) oldFrame (newFrame H) := by
  intro p q W i j
  have m : W ≤ pre φ (p.target ⊓ q.target) := fun _ h ↦ ⟨p.le (i h),q.le (j h)⟩
  exact (preFrame_change φ p.defines q.defines inf_le_left inf_le_right m).trans
    (H.change p.defines q.defines p.le q.le p.numerator p.denominator
      q.numerator q.denominator inf_le_left inf_le_right i j m).symm

end Patch

end Pullback

end Cartier

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
