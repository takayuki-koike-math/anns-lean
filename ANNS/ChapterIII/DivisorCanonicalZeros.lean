module

public import ANNS.ChapterIII.DivisorCanonical
public import ANNS.ChapterIII.WeilLocalEquations

/-! # ANNS III.2.65. The zero divisor of the canonical section, with all multiplicities -/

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

def coefficient (hD : Effective D) (hf : Defines D f) : Sections R.space U :=
  coord hf (cutO D le_top (canonical hD))

theorem coefficient_regular (hD : Effective D) (hf : Defines D f) :
    Regular R (coefficient hD hf) :=
  (unit_incl _).mp ((show incl R U (coefficient hD hf) = f.val from
    canonical_coordinate hD hf).symm ▸ f.isUnit)

theorem coefficient_unit (hD : Effective D) (hf : Defines D f) :
    liftUnit (coefficient_regular hD hf) = f := Units.ext (canonical_coordinate hD hf)

theorem coefficient_positive (hD : Effective D) (hf : Defines D f) (p : U) :
    positive (coefficient_regular hD hf p) = value R p.val D := by
  rw [positive,← at_lift,coefficient_unit]
  exact defines_iff.mp hf p

/-- Local coefficients of σ, up to associates. The choices play no role in the divisor. -/
def zeroFamily (hD : Effective D) : Family R where
  germ x := (effective_at hD x).choose.val
  local_eq x := by
    obtain ⟨V,hx,g,hg⟩ := local_equation D x
    refine ⟨V,hx,coefficient hD hg,fun p ↦ ?_⟩
    exact (same_positive (effective_at hD p.val).choose.property
      (coefficient_regular hD hg p)).mp
        ((effective_at hD p.val).choose_spec.trans (coefficient_positive hD hg p).symm)

theorem zero_regular (hD : Effective D) : RegularFamily (zeroFamily hD) :=
  fun x ↦ (effective_at hD x).choose.property

theorem zero_associated (hD : Effective D) (hf : Defines D f) (p : U) :
    Associated ((zeroFamily hD).germ p.val) (germAt R p.property (coefficient hD hf)) :=
  (same_positive (zero_regular hD p.val) (coefficient_regular hD hf p)).mp
    ((effective_at hD p.val).choose_spec.trans (coefficient_positive hD hf p).symm)

theorem zero_cartier (hD : Effective D) : ofFamily (zero_regular hD) = D :=
  Cartier.ext fun x ↦ (effective_at hD x).choose_spec

theorem zero_weil (h : IsComplexManifold R) (hD : Effective D) :
    Principal.zeroDivisor h (ne_of_regular (zero_regular hD)) = toWeil h D := by
  rw [← toWeil_family h (zero_regular hD),zero_cartier]

theorem zero_ofWeil (h : IsComplexManifold R) (L : Weil.Divisor R) (hl : Weil.Effective L) :
    ∃ hD : Effective (ofWeil h L),
      Principal.zeroDivisor h (ne_of_regular (zero_regular hD)) = L := by
  have hD := (effective_compare h (ofWeil h L)).mpr (by rw [toWeil_ofWeil];exact hl)
  exact ⟨hD,(zero_weil h hD).trans (toWeil_ofWeil h L)⟩

end Twist

end Cartier

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
