module

public import ANNS.ChapterIII.SuccessiveOrders
public import ANNS.ChapterIII.StrictSingle
public import ANNS.ChapterIII.DivisorGlobalIdeal

/-! # ANNS III.2.70. Prime transforms, set-theoretic inverse images, and global equations. -/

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

theorem global_transform {a : Sections R.space ⊤} (ha : Regular R a) :
    pointTotal h hp (Principal.divisor h (liftUnit ha)) =
      pointStrict h hp (Principal.divisor h (liftUnit ha)) +
      ((pointOrder (germAt R (show x ∈ (⊤ : Opens R.space) from trivial) a)).toNat : ℤ) •
        single (exceptional h hp) :=
  (formula_166 h hp (global_effective ha) ha rfl trivial).2

theorem singleton_transform (hn : 1 ≤ n) (P : Weil.Component R) :
    pointStrict h hp (single P) = single (liftPrime h (upstairs h hp)
      (blowdown_over h hp) (point_small h (x := x) (by omega)) P) :=
  strict_single _ _ _ _ P

theorem prime_inverse (hn : 1 ≤ n) (P : Weil.Component R) (hx : x ∈ P.val) :
    (blowdown h hp).val.base ⁻¹' P.val = strict (blowdown h hp) {x} P.val ∪
      (exceptional h hp).val ∧
    strict (blowdown h hp) {x} P.val ⊂ (blowdown h hp).val.base ⁻¹' P.val := by
  have ha := singleton_subset_iff.mpr hx
  exact ⟨total_set _ (analytic_closed P.property.1) ha,
    strict_ne_total h (upstairs h hp) (blowdown_over h hp) (point_small h (by omega))
      P ha (exceptional h hp) (exceptional_fiber h hp).le⟩

end Modification

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
