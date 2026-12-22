module

public import ANNS.ChapterIII.DivisorFunctional
public import ANNS.ChapterIII.SinglePrimeDivisor

/-! # ANNS III.2.98. The divisor pairing is a homomorphism, normalized on every prime divisor -/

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

namespace Integration

open Reduction Modification Resolution Dimension LocRingSpC
attribute [local instance] OpenLift.incl_open
open scoped ENat

variable {p q : ℕ} {S : LocRingSpC} {π : T ⟶ R}

open Source
open scoped ComplexOrder

variable (h : IsComplexManifold R) (a : h.chart.atlas.Pure n)
    (C : Centers h a) (K : CompactExhaustion R.space)

namespace DivisorCurrent

open Weil (Divisor Component Effective meeting on_compact)
open ManifoldExteriorDerivative
open scoped BoundedContinuousFunction

namespace Family

variable {h a C K} (F : Family h a C K k) (D : Divisor R)

theorem add (E : Divisor R) : F.total (D + E) = F.total D + F.total E := by
  apply ContinuousLinearMap.ext
  intro f
  change F.pairing (D+E) f = F.pairing D f + F.pairing E f
  apply (F.hasSum (D+E) f).unique
  have he : F.summand (D+E) f = F.summand D f + F.summand E f := by
    funext P
    change ((D.val P + E.val P : ℤ) : ℂ) * F.term P f =
      (D.val P : ℂ) * F.term P f + (E.val P : ℂ) * F.term P f
    rw [Int.cast_add,add_mul]
  rw [he]
  exact (F.hasSum D f).add (F.hasSum E f)

def hom : Divisor R →+ StrongDual ℂ (Test h a C K k) where
  toFun := F.total
  map_add' D E := F.add D E
  map_zero' := by
    apply ContinuousLinearMap.ext
    intro f
    rw [F.total_apply]
    change (∑' P : Component R,((0 : ℤ) : ℂ) * F.term P f) = (0 : ℂ)
    simp

theorem single (P : Component R) : F.total (Principal.single P) = F.term P := by
  apply ContinuousLinearMap.ext
  intro f
  rw [F.total_apply,tsum_eq_single P]
  · simp [Principal.single_apply]
  intro Q h
  rw [Principal.single_apply,ite_eq_right h,Int.cast_zero,zero_mul]

theorem multiple (r : ℤ) (P : Component R) :
    F.total (r • Principal.single P) = r • F.term P :=
  (map_zsmul F.hom _ _).trans (congrArg (r • ·) (F.single P))

theorem negate : F.total (-D) = -F.total D := map_neg F.hom D

end Family

end DivisorCurrent

end Integration

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
