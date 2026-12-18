module

public import ANNS.ChapterIII.DivisorPullExistence

/-! # ANNS III.2.70. The exact non-zero-divisor criterion for effective pullbacks -/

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

theorem CanPull.regular (H : CanPull φ D) {a : Sections R.space U} {ha : Regular R a}
    (hd : Defines D (liftUnit ha)) (i : Z ≤ pre φ U) : Regular T (read φ i a) := by
  intro p
  rw [germ_read]
  obtain ⟨v,hv⟩ := H p.val
  rw [← defines_iff.mp hd ⟨_,i p.property⟩,class_lift] at hv
  exact hv.regular _

theorem effective_criterion (hD : Effective D) :
    CanPull φ D ↔ ∀ (U : Opens R.space) (a : Sections R.space U) (ha : Regular R a),
      Defines D (liftUnit ha) → Regular T (read φ (le_refl (pre φ U)) a) := by
  refine ⟨fun _ _ _ _ h ↦ CanPull.regular ‹_› h _,fun h y ↦ ?_⟩
  obtain ⟨U,hu,a,ha,hd⟩ := hD (φ.val.base y)
  have he := carries_read ha (le_refl (pre φ U)) (h U a ha hd) ⟨y,hu⟩
  exact ⟨_,(defines_iff.mp hd ⟨_,hu⟩) ▸ he⟩

theorem IsPull.equation (H : IsPull φ D F) {s : Sections R.space U} {hs : Regular R s}
    (hd : Defines D (liftUnit hs)) (i : Z ≤ pre φ U) :
    Defines F (liftUnit (H.canPull.regular hd i)) := by
  apply defines_iff.mpr
  intro p
  have A := H p.val
  rw [← defines_iff.mp hd ⟨_,i p.property⟩] at A
  exact (carries_read hs i _ p).unique A

theorem IsPull.effective (H : IsPull φ D F) (hD : Effective D) : Effective F := by
  intro y
  obtain ⟨U,hu,s,hs,hd⟩ := hD (φ.val.base y)
  exact ⟨pre φ U,hu,_,_,H.equation hd le_rfl⟩

theorem cannot_pull_zero (x : T.space) {a : Sections R.space U} {ha : Regular R a}
    (hd : Defines D (liftUnit ha)) (hx : φ.val.base x ∈ U)
    (he : sharp φ x (germAt R hx a) = 0) : ¬ CanPull φ D := by
  intro H
  have h := H.regular hd (le_refl (pre φ U)) ⟨x,hx⟩
  rw [germ_read] at h
  exact nonZeroDivisors.ne_zero h he

end Pullback

end Cartier

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
