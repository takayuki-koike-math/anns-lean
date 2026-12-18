module

public import ANNS.ChapterIII.OverPrime

/-! # ANNS III.2.64. Zero divisors and signed pairs commute with restriction to arbitrary open submanifolds -/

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

namespace Principal

open AnalyticGeometry.Codimension LocalEquation Along Dimension
open scoped ENat

variable {F G : Family R}

open Fractions
open scoped nonZeroDivisors

variable (i : R ⟶ T) [LocallyRingedSpace.IsOpenImmersion i.val]

theorem restrict_zeroDivisor (h : IsComplexManifold R) (k : IsComplexManifold T)
    {H : Family T} (hn : NonvanishingGerms H) :
    Weil.restrict i (example_2_31_i h) (zeroDivisor k hn) = zeroDivisor h (pull_ne i hn) := by
  apply Weil.ext
  intro B
  by_cases he : ∃ P : PrimeSet T, Weil.Over i B P
  · obtain ⟨P,ho⟩ := he
    rw [Weil.restrict_eq i _ (example_2_31_i k) _ ho]
    change amount H P = amount (pullFamily i H) B
    rw [amount,amount,exponent_pull i h k ho]
  change Weil.coefficient i (zeroDivisor k hn) B = amount (pullFamily i H) B
  rw [Weil.coefficient,dite_eq_right he]
  exact (not_ne_iff.mp (mt (over_factor i h k hn B) he)).symm

def pullPair (h : IsComplexManifold R) (P : Cartier.Pair T) : Cartier.Pair R where
  num := pullFamily i P.num
  den := pullFamily i P.den
  regNum := Cartier.regular_of_ne h (pull_ne i (Cartier.ne_of_regular P.regNum))
  regDen := Cartier.regular_of_ne h (pull_ne i (Cartier.ne_of_regular P.regDen))

theorem restrict_pair (h : IsComplexManifold R) (k : IsComplexManifold T) (P : Cartier.Pair T) :
    Weil.restrict i (example_2_31_i h) (P.weil k) = (pullPair i h P).weil h := by
  rw [Cartier.Pair.weil,map_sub,restrict_zeroDivisor i h k,restrict_zeroDivisor i h k]
  rfl

end Principal

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
