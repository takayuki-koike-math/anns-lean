module

public import ANNS.ChapterIII.PointIdealPowers

/-! # ANNS III.2.70. A criterion for reading point order on the inverse image of the center. -/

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

variable {h : IsComplexManifold R} {k : IsComplexManifold T}

open ANNS.ChapterIII.VanishingOrder IsLocalRing Twist Along
open scoped ENat

variable {E : Set T.space} {I : DefiningIdeal R} {L : Cartier.Divisor R} {F : Cartier.Divisor T}

/-- Every germ in the ideal at x has order ≥ m if its extended ideal is contained in
the m-th power of the reduced fibre ideal along E. This tests arbitrary ideals. -/
def Reflects (φ : T ⟶ R) (E : Set T.space) (x : R.space) : Prop :=
  ∀ (I : DefiningIdeal R) (m : ℕ), (∀ y ∈ E,
    Ideal.map (sharp φ y) (I.atPoint (φ.val.base y)) ≤ (vanishing T E).atPoint y ^ m) →
    I.atPoint x ≤ maximalIdeal (LocalRing R x) ^ m

theorem Reflects.test (a : Reflects φ E x) (he : E ⊆ φ.val.base ⁻¹' {x})
    (I : DefiningIdeal R) (m : ℕ) :
    (∀ y ∈ E, (extendIdeal φ I).atPoint y ≤ (vanishing T E).atPoint y ^ m) ↔
      I.atPoint x ≤ maximalIdeal (LocalRing R x) ^ m := by
  simp only [extended_stalk]
  exact ⟨a I m,fun h ↦ fiber_powers he h⟩

theorem point_le (hL : Effective L) (x : R.space) (m : ℕ) :
    (m : ℕ∞) ≤ pointOrder ((zeroFamily hL).germ x) ↔
      (ideal hL).atPoint x ≤ maximalIdeal (LocalRing R x) ^ m := by
  rw [le_pointOrder,ideal_stalk,Ideal.span_singleton_le_iff_mem]

theorem along_le (hF : Effective F) (E : Set T.space) (m : ℕ) :
    (m : ℕ∞) ≤ exponent E (zeroFamily hF) ↔
      ∀ y ∈ E, (ideal hF).atPoint y ≤ (vanishing T E).atPoint y ^ m := by
  simp only [le_exponent,AtLeast,ideal_stalk,Ideal.span_singleton_le_iff_mem]

theorem Reflects.order (a : Reflects φ E x) (he : E ⊆ φ.val.base ⁻¹' {x})
    (H : IsPull φ L F) (hL : Effective L) :
    exponent E (zeroFamily (H.effective hL)) = pointOrder ((zeroFamily hL).germ x) := by
  apply ENat.eq_of_forall_natCast_le_iff
  intro m
  rw [along_le,point_le,H.ideal_eq]
  exact a.test he (ideal hL) m

end Modification

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
