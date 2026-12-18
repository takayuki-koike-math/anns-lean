module

public import ANNS.ChapterIII.DivisorTransitionPull
public import ANNS.ChapterIII.FrameMatching
public import ANNS.ChapterII.FramePullbackTransition

/-! # ANNS III.2.70. The actual inverse-image module in the coordinates furnished by a local equation -/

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

abbrev ringed (φ : T ⟶ R) : T.space.toRingedSpace ⟶ R.space.toRingedSpace :=
  InducedCategory.homMk φ.val.toHom

abbrev inverseLine (φ : T ⟶ R) (D : Divisor R) :=
  (Modules.inverse (ringed φ)).obj (Twist.sheaf D)

def preFrame (φ : T ⟶ R) {f : (M R U)ˣ} (hf : Defines D f) :
    Descent.Frame (inverseLine φ D) (pre φ U) :=
  (FramePullback.triv (ringed φ) (chart hf)).lineFrame

theorem preFrame_change (φ : T ⟶ R) {f : (M R U)ˣ} {g : (M R V)ˣ}
    (hf : Defines D f) (hg : Defines D g) (i : W ≤ U) (j : W ≤ V) (m : Z ≤ pre φ W) :
    coeff (preFrame φ hf) (preFrame φ hg) (m.trans (FramePullback.le (ringed φ) i))
      (m.trans (FramePullback.le (ringed φ) j)) = read φ m (Eqn.change hf hg i j).val := by
  have he :
      coeff (preFrame φ hf) (preFrame φ hg) (FramePullback.le (ringed φ) i)
        (FramePullback.le (ringed φ) j) =
      FramePullback.ringMap (ringed φ) W (Eqn.change hf hg i j).val := by
    unfold preFrame
    rw [Triv.line_change,FramePullback.change]
    change FramePullback.ringMap (ringed φ) W (((chart hf).change (chart hg) i j).val 0 0) = _
    exact congrArg (FramePullback.ringMap (ringed φ) W)
      (Triv.line_change (chart hf) (chart hg) i j).symm
  refine Eq.trans ?_ (congrArg (cut m) he)
  have e := trans_res (preFrame φ hf) (preFrame φ hg) (FramePullback.le (ringed φ) i)
    (FramePullback.le (ringed φ) j) m
  exact congrArg (fun u ↦ (Additive.toMul u).val) e.symm

end Pullback

end Cartier

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
