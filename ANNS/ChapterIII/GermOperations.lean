module

public import ANNS.ChapterIII.AnalyticUnion

/-! # ANNS III.2.39. Intersection, union and product in the local correspondence -/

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

theorem analytic_iff_zero (h : IsComplexSpace R) :
    Analytic R x P ↔ ∃ I, zeroGerm h I = P :=
  ⟨fun hp ↦ ⟨_,zero_germ_inverse h hp⟩,by rintro ⟨I,rfl⟩; exact zero_analytic h I⟩

theorem eq_of_ideals (h : IsComplexSpace R) (hp : Analytic R x P) (hq : Analytic R x Q)
    (e : germIdeal R x P = germIdeal R x Q) : P = Q :=
  (zero_germ_inverse h hp).symm.trans ((congrArg (zeroGerm h) e).trans (zero_germ_inverse h hq))

theorem Analytic.inf (h : IsComplexSpace R) (hp : Analytic R x P) (hq : Analytic R x Q) :
    Analytic R x (P ⊓ Q) := by
  rw [← zero_germ_inverse h hp,← zero_germ_inverse h hq,← zero_sup]
  exact zero_analytic h _

theorem zero_inf (h : IsComplexSpace R) (I J : Ideal (LocalRing R x)) :
    zeroGerm h (I ⊓ J) = zeroGerm h I ⊔ zeroGerm h J := by
  apply eq_of_ideals h (zero_analytic h _) ((zero_analytic h _).sup (zero_analytic h _))
  rw [ideal_sup h,theorem_2_37,theorem_2_37,theorem_2_37,Ideal.radical_inf]

theorem zero_mul (h : IsComplexSpace R) (I J : Ideal (LocalRing R x)) :
    zeroGerm h (I * J) = zeroGerm h I ⊔ zeroGerm h J := by
  apply eq_of_ideals h (zero_analytic h _) ((zero_analytic h _).sup (zero_analytic h _))
  rw [ideal_sup h,theorem_2_37,theorem_2_37,theorem_2_37,Ideal.radical_mul]

theorem ideal_inf (h : IsComplexSpace R) (hp : Analytic R x P) (hq : Analytic R x Q) :
    germIdeal R x (P ⊓ Q) = (germIdeal R x P ⊔ germIdeal R x Q).radical := by
  rw [← theorem_2_37 h,zero_sup,zero_germ_inverse h hp,zero_germ_inverse h hq]

theorem le_single (h : IsComplexSpace R) (P : SetGerm R x) (a : LocalRing R x) :
    P ≤ zeroGerm h (Ideal.span {a}) ↔ a ∈ germIdeal R x P := by
  rw [le_zero,Ideal.span_singleton_le_iff_mem]

end Branches

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
