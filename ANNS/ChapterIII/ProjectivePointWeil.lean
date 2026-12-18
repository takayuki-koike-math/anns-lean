module

public import ANNS.ChapterIII.ProjectivePointDivisor
public import ANNS.ChapterIII.DivisorBundleRead

/-! # ANNS III.2.66. The canonical section vanishes simply at [0:1] -/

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

namespace PointOnLine

open ANNS.Projective ProjectiveAtlas ProjectiveMetric ProjectiveMetric.Annuli
open LocalEquation Fractions Principal Along
open scoped LinearAlgebra.Projectivization nonZeroDivisors

set_option maxRecDepth 4096

theorem zeros_p : ({p} : Set (Space 1)) = zeros family := by
  ext x
  change x = p ↔ ¬IsUnit (germ x)
  constructor
  · rintro rfl
    rw [at_p]
    exact prime_z.not_isUnit
  exact fun h ↦ Classical.byContradiction fun e ↦ h (unit_off e)

def pointPrime : PrimeSet base := ⟨{p},(Weil.on_manifold manifold).mpr
  ⟨by rw [zeros_p];exact zeros_hypersurface manifold (Cartier.ne_of_regular regular),
    Cartier.Twist.Multiplicity.point_irreducible _ _⟩⟩

theorem weil_point : Cartier.toWeil manifold divisorP = single pointPrime := by
  rw [divisorP,Cartier.toWeil_family]
  have h : Prime (family.germ p) := by change Prime (germ p); rw [at_p];exact prime_z
  exact zeroDivisor_single manifold _ _ zeros_p h

theorem simple : Principal.zeroDivisor manifold
    (Cartier.ne_of_regular (Cartier.Twist.zero_regular effective)) = single pointPrime :=
  (Cartier.Twist.zero_weil manifold effective).trans weil_point

theorem simple_order : exponent pointPrime.val (Cartier.Twist.zeroFamily effective) = 1 := by
  have h := congrArg (fun a : Weil.Divisor base ↦ a.val pointPrime) simple
  change ((exponent pointPrime.val (Cartier.Twist.zeroFamily effective)).toNat : ℤ) =
    (single pointPrime).val pointPrime at h
  rw [single_apply,ite_eq_left rfl] at h
  have hf := exponent_finite manifold (Cartier.ne_of_regular (Cartier.Twist.zero_regular effective))
    pointPrime
  rw [← ENat.natCast_toNat hf,show (exponent pointPrime.val
    (Cartier.Twist.zeroFamily effective)).toNat = 1 by omega,Nat.cast_one]

end PointOnLine

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
