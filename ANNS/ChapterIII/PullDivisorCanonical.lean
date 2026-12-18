module

public import ANNS.ChapterIII.DivisorPullLine
public import ANNS.ChapterIII.EffectivePullCriterion

/-! # ANNS III.2.70. The comparison transports the actual canonical section of an effective divisor -/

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

variable {a b : Sections R.space U} {ha : Regular R a} {hb : Regular R b}

theorem clear_canonical (hD : Effective D) (hd : Defines D (liftUnit ha / liftUnit hb)) :
    coord hd (cutO D le_top (canonical hD)) * b = a := by
  apply incl_injective R U
  rw [map_mul,canonical_coordinate]
  exact congrArg Units.val (div_mul_cancel (liftUnit ha) (liftUnit hb))

theorem canonical_pull_value (H : IsPull φ D F) (hD : Effective D) (p : Patch φ D) :
    read φ p.le (coord p.defines (cutO D le_top (canonical hD))) =
      coord (p.equation H) (cutO F le_top (canonical (H.effective hD))) := by
  apply incl_injective T p.source
  apply ((unit_incl _).mpr p.denominator).mul_left_inj.mp
  rw [← map_mul,← map_mul,← map_mul,clear_canonical,clear_canonical]

theorem canonical_pull (h : IsComplexSpace R) (k : IsComplexSpace T)
    (H : IsPull φ D F) (hD : Effective D) :
    (lineIso h k H).hom.val.app (op ⊤) (pullGlobal φ (canonical hD)) =
      canonical (H.effective hD) := by
  apply Descent.sec_ext (M := Twist.sheaf F) (Patch.cover h k H.canPull)
  intro p
  have he := (patch_formula h k H (pullGlobal φ (canonical hD)) p).trans
    ((old_value (canonical hD) p).trans (canonical_pull_value H hD p))
  have eq : resM (M := Twist.sheaf F) (le_top : p.source ≤ ⊤)
      ((lineIso h k H).hom.val.app (op ⊤) (pullGlobal φ (canonical hD))) =
      resM (M := Twist.sheaf F) le_top (canonical (H.effective hD)) :=
    (Descent.Framing.coord (Patch.newFrame H p) le_rfl).injective he
  exact (show ∀ P : Opens T.space, ∀ e : p.source = P,
    resM (M := Twist.sheaf F) (le_top : P ≤ ⊤)
      ((lineIso h k H).hom.val.app (op ⊤) (pullGlobal φ (canonical hD))) =
      resM (M := Twist.sheaf F) le_top (canonical (H.effective hD)) from
        fun _ e ↦ e ▸ eq) _ (inf_eq_right.mpr le_top).symm

end Pullback

end Cartier

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
