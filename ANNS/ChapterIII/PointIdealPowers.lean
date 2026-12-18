module

public import ANNS.ChapterIII.FiniteModification
public import ANNS.ChapterIII.EffectiveIdealPull

/-! # ANNS III.2.70. Powers of the maximal ideal map into powers of the ideal of the fibre. -/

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

theorem point_stalk (x : R.space) :
    (vanishing R {x}).atPoint x = maximalIdeal (LocalRing R x) :=
  Dimension.point_ideal x

theorem at_zero {y : T.space} (hy : y ∈ E) :
    (vanishing T E).atPoint y ≤ maximalIdeal (LocalRing T y) := by
  rw [← point_stalk]
  exact vanishing_le (Eventually.of_forall fun _ he ↦ (Set.singleton_subset_iff.mpr hy) he)

theorem fiber_map (he : E ⊆ φ.val.base ⁻¹' {x}) (y : T.space) :
    Ideal.map (sharp φ y) ((vanishing R {x}).atPoint (φ.val.base y)) ≤
      (vanishing T E).atPoint y :=
  Ideal.map_le_iff_le_comap.mpr (((vanishing T E).pulls_germs _ φ).mp
    (vanishing_pull φ (Set.mapsTo_iff_subset_preimage.mpr he)) y)

theorem fiber_powers (he : E ⊆ φ.val.base ⁻¹' {x})
    (hi : I.atPoint x ≤ maximalIdeal (LocalRing R x) ^ n) (y : T.space) (hy : y ∈ E) :
    Ideal.map (sharp φ y) (I.atPoint (φ.val.base y)) ≤ (vanishing T E).atPoint y ^ n := by
  have e : φ.val.base y = x := he hy
  have hi' : I.atPoint (φ.val.base y) ≤
      (vanishing R {x}).atPoint (φ.val.base y) ^ n := by
    rw [e,point_stalk]
    exact hi
  refine (Ideal.map_mono (f := sharp φ y) hi').trans ?_
  rw [Ideal.map_pow]
  exact pow_le_pow_left' (fiber_map he y) _

end Modification

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
