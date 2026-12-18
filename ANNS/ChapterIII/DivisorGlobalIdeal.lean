module

public import ANNS.ChapterIII.DivisorIdealIso
public import ANNS.ChapterII.RankDescentTransport

/-! # ANNS III.2.65. A global regular equation gives its generated ideal sheaf -/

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

theorem ideal_rank (hD : Effective D) : Modules.Invertible (ideal hD).asModule :=
  RankDescent.rank_of_iso (idealIso hD) (rank _)

theorem global_effective {a : Sections R.space ⊤} (ha : Regular R a) :
    Effective (principal R ⊤ (liftUnit ha)) :=
  (principal_effective_iff _).mpr ⟨a,rfl⟩

theorem global_ideal (hD : Effective D) {a : Sections R.space ⊤}
    (ha : Regular R a) (hf : Defines D (liftUnit ha)) :
    ideal hD = DefiningIdeal.generated (R := R) (fun _ : Fin 1 ↦ a) := by
  apply DefiningIdeal.ext_stalk
  intro p
  rw [ideal_equation hD ha hf ⟨p,trivial⟩,DefiningIdeal.generated_germs,Set.range_const]

theorem global_pow {a : Sections R.space U} (ha : Regular R a) (k : ℕ) :
    Regular R (a ^ k) := by
  intro p
  rw [map_pow]
  exact pow_mem (ha p) k

theorem lift_pow {a : Sections R.space U} (ha : Regular R a) (k : ℕ) :
    liftUnit (global_pow ha k) = liftUnit ha ^ k :=
  Units.ext ((map_pow (incl R U) a k).trans (Units.val_pow_eq_pow_val (liftUnit ha) k).symm)

end Twist

end Cartier

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
