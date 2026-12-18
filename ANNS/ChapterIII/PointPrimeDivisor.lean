module

public import ANNS.ChapterIII.DoublePointStalk
public import ANNS.ChapterIII.PrimeSectionDivisor

/-! # ANNS III.2.65. The prime divisor at the origin of the complex line -/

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

namespace Multiplicity

open Atlas.DoublePoint Principal Along


abbrev base := Atlas.line.object
abbrev z : Sections base.space ⊤ := variableZ ⊤
abbrev center : base.space := (0 : ℂ)

theorem primeZ : Prime ((Family.ofSection base z).germ center) := by
  apply (Ideal.span_singleton_prime germ_ne).mp
  rw [← germ_ideal,Atlas.pointIdeal_stalk]
  infer_instance

theorem regZ : Regular base z := by
  let : PreconnectedSpace base.space := inferInstanceAs (PreconnectedSpace ℂ)
  exact regular_of_prime Atlas.line.manifold primeZ

theorem zeroZ : ({0} : Set ℂ) = zerosOf base z := by
  ext w
  rw [mem_zerosOf]
  exact Iff.of_eq (congrArg (· = (0 : ℂ)) (Atlas.value (variableZ ⊤) ⟨w,trivial⟩).symm)

theorem point_irreducible (R : LocRingSpC) (p : R.space) : Components.Irreducible R {p} :=
  ⟨Set.singleton_nonempty _,fun _ _ _ _ h ↦
    (Set.singleton_subset_iff.mp h).imp Set.singleton_subset_iff.mpr Set.singleton_subset_iff.mpr⟩

def point : PrimeSet base := ⟨{center},zerosOf_prime Atlas.line.manifold regZ
  (point_irreducible _ _) zeroZ⟩

theorem divisor_z : Principal.divisor Atlas.line.manifold (liftUnit regZ) = single point :=
  divisor_single Atlas.line.manifold regZ point zeroZ primeZ

end Multiplicity

end Twist

end Cartier

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
