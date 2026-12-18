module

public import ANNS.ChapterIII.GermOperations

/-! # ANNS III.2.39. Irreducibility of an analytic germ is primality of its vanishing ideal -/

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

namespace Branches

variable {P Q Z : SetGerm R x} {I J : Ideal (LocalRing R x)}

/-- A nonempty irreducible analytic subgerm. Equality takes place in the
lattice of all set germs, so shrinking either representative is harmless. -/
def Irreducible (R : LocRingSpC) (x : R.space) (P : SetGerm R x) : Prop :=
  Analytic R x P ∧ P ≠ ⊥ ∧
    ∀ Q Z, Analytic R x Q → Analytic R x Z → P = Q ⊔ Z → P = Q ∨ P = Z

theorem Irreducible.cover (hP : Irreducible R x P) (h : IsComplexSpace R)
    (hQ : Analytic R x Q) (hZ : Analytic R x Z) (e : P ≤ Q ⊔ Z) : P ≤ Q ∨ P ≤ Z := by
  have he : P = (P ⊓ Q) ⊔ (P ⊓ Z) := by rw [← inf_sup_left,inf_eq_left.mpr e]
  exact (hP.2.2 _ _ (hP.1.inf h hQ) (hP.1.inf h hZ) he).imp
    (fun f ↦ f.le.trans inf_le_right) (fun f ↦ f.le.trans inf_le_right)

theorem Irreducible.prime (hP : Irreducible R x P) (h : IsComplexSpace R) :
    (germIdeal R x P).IsPrime := by
  refine Ideal.isPrime_iff.mpr ⟨mt (proper_iff P).mp hP.2.1,?_⟩
  intro a b hab
  rw [← le_single h,← Ideal.span_singleton_mul_span_singleton,zero_mul] at hab
  exact (hP.cover h (zero_analytic h _) (zero_analytic h _) hab).imp
    (le_single h _ _).mp (le_single h _ _).mp

theorem of_prime (h : IsComplexSpace R) (hp : Analytic R x P)
    (hi : (germIdeal R x P).IsPrime) : Irreducible R x P := by
  refine ⟨hp,mt (proper_iff P).mpr hi.ne_top,?_⟩
  intro Q Z hq hz e
  have he : germIdeal R x Q ⊓ germIdeal R x Z ≤ germIdeal R x P := by
    rw [← ideal_sup h,← e]
  exact (hi.inf_le.mp he).imp
    (fun hle ↦ le_antisymm ((reverse h hq).mpr hle) (le_sup_left.trans_eq e.symm))
    (fun hle ↦ le_antisymm ((reverse h hz).mpr hle) (le_sup_right.trans_eq e.symm))

theorem irreducible_iff (h : IsComplexSpace R) (hp : Analytic R x P) :
    Irreducible R x P ↔ (germIdeal R x P).IsPrime :=
  ⟨fun hP ↦ hP.prime h, of_prime h hp⟩

theorem irreducible_prime (h : IsComplexSpace R) (hi : I.IsPrime) :
    Irreducible R x (zeroGerm h I) := by
  rw [irreducible_iff h (zero_analytic _ _),theorem_2_37,hi.radical]
  exact hi

end Branches

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
