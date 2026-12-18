module

public import ANNS.ChapterIII.ConeReducedEquation
public import ANNS.ChapterIII.ReducedPrimePull
public import ANNS.ChapterIII.WeilCartier

/-! # ANNS III.2.68. On every punctured open the Cartier equations 1 and z have Weil divisor D. -/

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

namespace QuadraticCone

open Atlas AnalyticGeometry AnalyticGeometry.Dimension AnalyticGeometry.Fractions
open AnalyticGeometry.LocalEquation
open QuotientCoherence (germAt)
open scoped nonZeroDivisors ENat

open AnalyticGeometry.Cartier AnalyticGeometry.Cartier.Pullback AnalyticGeometry.Cartier.Puncture

namespace SmoothPart

variable (i : R ⟶ X) [LocallyRingedSpace.IsOpenImmersion i.val]

variable (hv : ∀ p : R.space, i.val.base p ≠ vertex)

open Along Principal

theorem eqn_prime (p : R.space) (hp : i.val.base p ∈ QuadraticCone.line)
    (hv : ∀ q : R.space, i.val.base q ≠ vertex) : Prime (eqn i p) := by
  rw [eqn,ite_eq_left hp]
  exact (MulEquiv.prime_iff (openStalk i p)).mpr (z_prime _ hp (hv p))

theorem locus : zeros (equationFamily i hv) = i.val.base ⁻¹' linePrime.val := by
  ext p
  change ¬ IsUnit (eqn i p) ↔ i.val.base p ∈ QuadraticCone.line
  constructor
  · intro hn
    by_contra he
    rw [eqn,ite_eq_right he] at hn
    exact hn isUnit_one
  exact fun he ↦ (eqn_prime i p he hv).not_isUnit

def localLine := ofFamily (reg i hv)

theorem carries_transverse (p : R.space) :
    Carries (sharp i p) (transverse (i.val.base p)) (Cartier.value R p (localLine i hv)) := by
  have et : Cartier.value R p (localLine i hv) = positive (reg i hv p) := rfl
  rw [et]
  by_cases hp : i.val.base p ∈ QuadraticCone.line
  · rw [along _ hp,Pullback.pos_eq (reg i hv p)
      (regular_map (openStalk i p) (regular_germ _ 2)) (ite_eq_left hp)]
    exact Carries.of_positive _ _
  rw [away _ hp,Pullback.pos_eq (reg i hv p) (one_mem _) (ite_eq_right hp),positive_one]
  exact Carries.one _

theorem comparison (h : IsComplexManifold R) :
    toWeil h (localLine i hv) = Weil.restrict i (example_2_31_i h) D := by
  rw [localLine,toWeil_family]
  refine (restrict_single_of_squarefree i h space _ linePrime (locus i hv) ?_).symm
  intro p hp
  let := ((corollary_2_5 h).2 p).2.1
  exact (eqn_prime i p ((locus i hv).le hp) hv).squarefree

end SmoothPart

end QuadraticCone

end ANNS.ChapterIII.ComplexGeometry
