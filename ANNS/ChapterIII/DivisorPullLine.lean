module

public import ANNS.ChapterIII.DivisorPullPatch
public import ANNS.ChapterIII.DivisorCanonical

/-! # ANNS III.2.70. Comparison isomorphism of invertible sheaves and its local formula -/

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

theorem inverse_rank (φ : T ⟶ R) (D : Divisor R) :
    Modules.Invertible (inverseLine φ D) :=
  FramePullback.invertible (ringed φ) (Twist.rank D)

variable (h : IsComplexSpace R) (k : IsComplexSpace T) (H : IsPull φ D F)

def lineIso : inverseLine φ D ≅ Twist.sheaf F :=
  FrameMatching.iso Patch.le Patch.oldFrame (Patch.newFrame H)
    (Patch.cover h k H.canPull) (Patch.matching H)

theorem patch_formula (v : sec (inverseLine φ D) ⊤) (p : Patch φ D) :
    val (Patch.newFrame H p) le_rfl
      (resM le_top ((lineIso h k H).hom.val.app (op ⊤) v)) =
    val p.oldFrame p.le (resM le_top v) :=
  FrameMatching.formula Patch.le Patch.oldFrame (Patch.newFrame H)
    (Patch.cover h k H.canPull) (Patch.matching H) v p le_top le_rfl

def pullGlobal (φ : T ⟶ R) (s : O D ⊤) : sec (inverseLine φ D) ⊤ :=
  PullbackStalk.pullSection (ringed φ) (Twist.sheaf D) ⊤ s

theorem old_value (s : O D ⊤) (p : Patch φ D) :
    val p.oldFrame p.le (resM le_top (pullGlobal φ s)) =
      read φ p.le (coord p.defines (cutO D le_top s)) := by
  let q := ringed φ
  have he := FramePullback.triv_coord q (chart p.defines) le_rfl
    (resM (le_top : p.target ≤ ⊤) (M := Twist.sheaf D) s) 0
  rw [PullbackStalk.pullSection_res] at he
  have he' : val p.oldFrame le_rfl (resM le_top (pullGlobal φ s)) =
      FramePullback.ringMap q p.target (coord p.defines (cutO D le_top s)) := he
  rw [← Descent.res_comp p.le (le_top : pre φ p.target ≤ ⊤),val_res _ le_rfl,he']
  rfl

end Pullback

end Cartier

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
