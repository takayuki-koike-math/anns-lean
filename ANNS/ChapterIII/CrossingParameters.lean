module

public import ANNS.ChapterIII.HolomorphicDimension
public import ANNS.ChapterIII.ModelParameters

/-! # ANNS III.2.69. Prime, pairwise nonassociate centred coordinate germs on an arbitrary chart. -/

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

namespace Crossings

open Dimension
open scoped ENat nonZeroDivisors

open Oka.Grauert.Coordinate
open scoped Weierstrass

theorem variable_span (i : Fin n) :
    ideal [i] = Ideal.span {variableAt i} := by
  simp [ideal]

theorem variable_prime (i : Fin n) : Prime (variableAt i) :=
  (Ideal.span_singleton_prime (variable_ne_zero i)).mp
    ((variable_span i) ▸ coordinate_prime [i])

theorem variable_distinct (i j : Fin n) (he : i ≠ j) : ¬ variableAt i ∣ variableAt j := by
  rw [← Ideal.mem_span_singleton,← variable_span,Oka.Grauert.Coordinate.mem_iff,
    evaluate_variable,ite_eq_right (by simpa using he.symm)]
  exact variable_ne_zero j

theorem translates (p : D) (i : Fin n) :
    center p (parameter p i) = variableAt i := by
  rw [center_parameter]
  apply Subtype.ext
  apply Germ.coe_eq.mpr
  exact Eventually.of_forall fun z ↦ by
    change (z - 0) i = z i
    rw [sub_zero]

theorem prime (p : D) (i : Fin n) : Prime (parameter p i) := by
  apply (MulEquiv.prime_iff (center p)).mp
  rw [translates]
  exact variable_prime i

theorem distinct (p : D) (i j : Fin n) (he : i ≠ j) :
    ¬ parameter p i ∣ parameter p j := by
  rw [← map_dvd_iff (center p),translates,translates]
  exact variable_distinct i j he

end Crossings

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
