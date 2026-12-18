module

public import ANNS.ChapterIII.PointPushforward

/-! # ANNS III.2.70. At the next center it is the total transform that supplies the multiplicity. -/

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

open PointBlowup Principal LocalEquation Fractions

variable (h : IsComplexManifold R) (hp : h.chart.dimension x = n+1)

theorem multiplicity_eq {D : Weil.Divisor R} (hD : Weil.Effective D) (x : R.space) :
    (multiplicity h hD x : ℕ∞) =
      pointOrder ((zeroFamily (zero_ofWeil h D hD).choose).germ x) :=
  ENat.natCast_toNat (order_finite h _ x)

theorem positive_iff {D : Weil.Divisor R} (hD : Weil.Effective D) (x : R.space) :
    0 < multiplicity h hD x ↔ x ∈ Weil.support D := by
  have hL := (zero_ofWeil h D hD).choose
  have hs : (ideal hL).support = Weil.support D := by
    rw [support_weil h hL,toWeil_ofWeil]
  rw [← hs,DefiningIdeal.mem_support,ideal_stalk,Ne,Ideal.span_singleton_eq_top,
    ← pointOrder_zero,← multiplicity_eq h hD,Nat.cast_eq_zero,Nat.pos_iff_ne_zero]

theorem coefficient_weil {D : Weil.Divisor R} (hD : Weil.Effective D) :
    (pointTotal h hp D).val (exceptional h hp) = (multiplicity h hD x : ℤ) := by
  have he := point_coefficient h hp (zero_ofWeil h D hD).choose
  rw [toWeil_ofWeil] at he
  exact he

/-- Formula (166) applied after an arbitrary preceding total transform. -/
theorem next_center (b : IsComplexManifold S) {π : R ⟶ S} (a : Full π)
    {D : Weil.Divisor S} (hD : Weil.Effective D) :
    transform b (upstairs h hp) (((blowdown_over h hp).full (upstairs h hp)).comp a) D =
      pointStrict h hp (transform b h a D) +
        (multiplicity h (transform_effective b h a hD) x : ℤ) • single (exceptional h hp) := by
  rw [transform_comp b h]
  exact point_weil h hp (transform_effective b h a hD)

end Modification

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
