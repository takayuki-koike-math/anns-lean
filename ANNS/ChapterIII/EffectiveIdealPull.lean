module

public import ANNS.ChapterIII.EffectivePullCriterion
public import ANNS.ChapterIII.ExtendDivisorIdeal
public import ANNS.ChapterIII.DivisorIdeal

/-! # ANNS III.2.70. Pullback of the ideal of an effective Cartier divisor and its support -/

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

theorem IsPull.ideal_map (H : IsPull φ D F) (hD : Effective D) (y : T.space) :
    (ideal (H.effective hD)).atPoint y =
      Ideal.map (sharp φ y) ((ideal hD).atPoint (φ.val.base y)) := by
  obtain ⟨U,hu,a,ha,hd⟩ := hD (φ.val.base y)
  rw [ideal_equation _ _ (H.equation hd (le_refl (pre φ U))) ⟨y,hu⟩,
    ideal_equation hD ha hd ⟨_,hu⟩,germ_read,Ideal.map_span,Set.image_singleton]

theorem IsPull.ideal_eq (H : IsPull φ D F) (hD : Effective D) :
    ideal (H.effective hD) = extendIdeal φ (ideal hD) := by
  apply DefiningIdeal.ext_stalk
  intro y
  rw [extended_stalk,H.ideal_map hD]

theorem IsPull.support (H : IsPull φ D F) (hD : Effective D) :
    (ideal (H.effective hD)).support = φ.val.base ⁻¹' (ideal hD).support := by
  ext y
  rw [mem_preimage,DefiningIdeal.mem_support,DefiningIdeal.mem_support,H.ideal_map hD,
    ideal_stalk,Ideal.map_span,Set.image_singleton,ne_eq,ne_eq,
    Ideal.span_singleton_eq_top,Ideal.span_singleton_eq_top]
  exact not_congr (isUnit_map_iff (sharp φ y) _)

end Pullback

end Cartier

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
