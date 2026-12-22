module

public import ANNS.ChapterIII.DivisorIdealIso

/-! # ANNS III.2.177. The ideal of a sum of effective divisors at every stalk -/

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

namespace Twist

variable {D E : Divisor R} {f g : (M R U)ˣ} {s t : M R U}

open Along

theorem product_effective (hD : Effective D) (hE : Effective E) : Effective (D*E) := by
  apply effective_iff.mpr
  intro x
  obtain ⟨a,ha⟩ := effective_at hD x
  obtain ⟨b,hb⟩ := effective_at hE x
  refine ⟨a*b,?_⟩
  rw [map_mul,← ha,← hb]
  exact positive_mul a.property b.property

theorem product_ideal (hD : Effective D) (hE : Effective E) (x : R.space) :
    (ideal (product_effective hD hE)).atPoint x =
      (ideal hD).atPoint x * (ideal hE).atPoint x := by
  rw [ideal_stalk,ideal_stalk,ideal_stalk,Ideal.span_singleton_mul_span_singleton]
  apply span_eq
  apply (same_positive (zero_regular _ _) (mul_mem (zero_regular hD x) (zero_regular hE x))).mp
  refine (effective_at (product_effective hD hE) x).choose_spec.trans ?_
  rw [map_mul,positive_mul (zero_regular hD x) (zero_regular hE x)]
  exact congrArg₂ (· * ·) (effective_at hD x).choose_spec.symm
    (effective_at hE x).choose_spec.symm

end Twist

end Cartier

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
