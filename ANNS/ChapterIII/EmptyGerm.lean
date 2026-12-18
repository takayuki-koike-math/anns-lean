module

public import ANNS.ChapterIII.GermDuality

/-! # ANNS III.2.39. Zero, empty sets and unions in the lattice of germs -/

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

theorem proper_iff (P : SetGerm R x) : germIdeal R x P = ⊤ ↔ P = ⊥ := by
  refine Filter.Germ.inductionOn P fun a ↦ ?_
  let A : Set R.space := {y | a y}
  change germIdeal R x (setGerm R x A) = ⊤ ↔ setGerm R x A = ⊥
  constructor
  · intro hP
    let v : x ∈ (⊤ : Opens R.space) := trivial
    have e : germAt R v (1 : Sections R.space ⊤) ∈ (vanishing R A).atPoint x := by
      rw [germIdeal_eq] at hP
      rw [hP]
      trivial
    have hz := (vanishing_germ v _).mp e
    apply bot_unique
    change setGerm R x A ≤ setGerm R x ∅
    refine set_le.mpr (hz.mono fun y hy ha ↦ ?_)
    exact (one_ne_zero ((map_one (R.value (U := ⊤) ⟨y,trivial⟩)).symm.trans
      (hy trivial ha))).elim
  intro h
  rw [h,germ_bot]

theorem zero_top (h : IsComplexSpace R) (x : R.space) :
    zeroGerm h (⊤ : Ideal (LocalRing R x)) = ⊥ := by
  rw [← proper_iff,theorem_2_37,Ideal.radical_eq_top]

theorem analytic_bot (h : IsComplexSpace R) (x : R.space) :
    Analytic R x ⊥ := zero_top h x ▸ zero_analytic h ⊤

theorem empty_iff (h : IsComplexSpace R) (I : Ideal (LocalRing R x)) :
    zeroGerm h I = ⊥ ↔ I = ⊤ := by
  rw [← proper_iff,theorem_2_37,Ideal.radical_eq_top]

theorem ideal_sup (h : IsComplexSpace R) (P Q : SetGerm R x) :
    germIdeal R x (P ⊔ Q) = germIdeal R x P ⊓ germIdeal R x Q := by
  apply le_antisymm
  · exact le_inf (germ_antitone _ le_sup_left) (germ_antitone _ le_sup_right)
  rw [← le_zero h,sup_le_iff,le_zero,le_zero]
  exact ⟨inf_le_left,inf_le_right⟩

theorem zero_sup (h : IsComplexSpace R) (I J : Ideal (LocalRing R x)) :
    zeroGerm h (I ⊔ J) = zeroGerm h I ⊓ zeroGerm h J := by
  apply le_antisymm
  · exact le_inf (zero_antitone h _ le_sup_left) (zero_antitone h _ le_sup_right)
  rw [le_zero,sup_le_iff,← le_zero h,← le_zero h]
  exact ⟨inf_le_left,inf_le_right⟩

end Branches

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
