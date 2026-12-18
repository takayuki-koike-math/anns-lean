module

public import ANNS.ChapterIII.StrictMultiplicity

/-! # ANNS III.2.70. The strict transform carries the original coefficients, and the difference is exceptional. -/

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

namespace Modification

open LocRingSpC

attribute [local instance] OpenLift.incl_open

variable {S L : LocRingSpC} {φ : T ⟶ R} {ψ : S ⟶ T}

open Components Dimension

open Cartier Cartier.Pullback

variable (h : IsComplexManifold R) (g : IsComplexManifold T)
    (f : Over φ A) (s : Small R A)

/-- Removing exceptional prime terms from a total transform preserves local finiteness. -/
def discard (φ : T ⟶ R) (A : Set R.space) : Weil.Divisor T →+ Weil.Divisor T where
  toFun L := ⟨fun Q ↦ if Exceptional φ A Q then 0 else L.val Q,by
    intro p
    obtain ⟨U,hu,hf⟩ := L.property p
    refine ⟨U,hu,hf.subset ?_⟩
    rintro Q ⟨hq,he⟩
    exact ⟨fun e ↦ hq (by simp [e]),he⟩⟩
  map_zero' := by
    apply Weil.ext
    intro Q
    change (if Exceptional φ A Q then (0:ℤ) else 0) = 0
    exact ite_self _
  map_add' L M := by
    apply Weil.ext
    intro Q
    change (if Exceptional φ A Q then 0 else L.val Q + M.val Q) =
      (if Exceptional φ A Q then 0 else L.val Q) + (if Exceptional φ A Q then 0 else M.val Q)
    split <;> simp

def strictDivisor : Weil.Divisor R →+ Weil.Divisor T :=
  (discard φ A).comp (transform h g (f.full g))

theorem strict_coeff (L : Weil.Divisor R) (Q : Weil.Component T) :
    (strictDivisor h g f L).val Q = if Exceptional φ A Q then 0 else (transform h g (f.full g) L).val Q :=
  rfl

theorem strict_at (L : Weil.Divisor R) (P : Weil.Component R) :
    (strictDivisor h g f L).val (liftPrime h g f s P) = L.val P := by
  rw [strict_coeff,ite_eq_right (lift_nonexceptional h g f s P),lift_coeff]

theorem strict_else (L : Weil.Divisor R) {Q : Weil.Component T}
    (hn : Q ∉ Set.range (liftPrime h g f s)) : (strictDivisor h g f L).val Q = 0 := by
  rw [strict_coeff]
  split
  · rfl
  next he => exact zero_off h g f s L Q he hn

theorem exceptional_support (L : Weil.Divisor R) :
    Weil.support (transform h g (f.full g) L - strictDivisor h g f L) ⊆ φ.val.base ⁻¹' A := by
  rintro p ⟨Q,hq,hp⟩
  by_cases he : Exceptional φ A Q
  · exact he hp
  change (transform h g (f.full g) L).val Q - (strictDivisor h g f L).val Q ≠ 0 at hq
  rw [strict_coeff,ite_eq_right he,sub_self] at hq
  exact False.elim (hq rfl)

end Modification

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
