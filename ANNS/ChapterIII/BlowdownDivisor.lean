module

public import ANNS.ChapterIII.ExceptionalCoefficient
public import ANNS.ChapterIII.ExceptionalPrime
public import ANNS.ChapterIII.OrderTransport

/-! # ANNS III.2.70. Transforms and the exceptional prime over a point of an arbitrary complex manifold. -/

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

abbrev upstairs : IsComplexManifold (blowup h hp) := (PointBlowup.manifold h hp).1

def exceptional : Weil.Component (blowup h hp) :=
  let := h.hausdorff
  let := h.countable
  exceptionalPrime (origin h hp)

theorem exceptional_fiber : (exceptional h hp).val = (blowdown h hp).val.base ⁻¹' {x} := rfl

theorem exceptional_simple : Crossings.HasSNC (single (exceptional h hp)) := by
  let := h.hausdorff
  let := h.countable
  exact exceptional_snc (origin h hp)

abbrev pointTotal : Weil.Divisor R →+ Weil.Divisor (blowup h hp) :=
  transform h (upstairs h hp) ((blowdown_over h hp).full (upstairs h hp))

abbrev pointStrict : Weil.Divisor R →+ Weil.Divisor (blowup h hp) :=
  strictDivisor h (upstairs h hp) (blowdown_over h hp)

theorem point_coefficient (hL : Effective L) :
    (pointTotal h hp (toWeil h L)).val (exceptional h hp) =
      ((pointOrder ((zeroFamily hL).germ x)).toNat : ℤ) := by
  rw [pointTotal,transform_cartier]
  exact Reflects.coeff (upstairs h hp) (exceptional h hp) (reflects_blowdown h hp)
    (exceptional_fiber h hp).le (isTotal _ _ _ _) hL

end Modification

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
