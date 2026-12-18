module

public import ANNS.ChapterIII.Ruckert
public import ANNS.ChapterIII.ComplexSecondCoherence

/-! # ANNS III.2.38. The sheaf of nilpotent germs and vanishing at all points -/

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

namespace Reduction

open DefiningIdeal

def nil (R : LocRingSpC) := radical (DefiningIdeal.zero R)

theorem atPoint (p : R.space) :
    (nil R).atPoint p = (⊥ : Ideal (LocalRing R p)).radical := by
  rw [nil,radical_stalk,zero_atPoint]

theorem mem_nil {p : R.space} (z : LocalRing R p) :
    z ∈ (nil R).atPoint p ↔ IsNilpotent z := by
  rw [atPoint]
  exact Iff.rfl

theorem sections (s : Sections R.space U) :
    s ∈ (nil R).onOpen U ↔ ∀ p : U, IsNilpotent (germAt R p.property s) := by
  rw [onOpen_iff]
  exact forall_congr' fun p ↦ mem_nil _

theorem all_points (R : LocRingSpC) : (nil R).support = Set.univ := by
  apply Set.eq_univ_of_forall
  intro p
  change (nil R).atPoint p ≠ ⊤
  intro h
  have hz : IsNilpotent (1 : LocalRing R p) :=
    (mem_nil _).mp (by rw [h]; trivial)
  obtain ⟨m,hm⟩ := hz
  rw [one_pow] at hm
  exact one_ne_zero hm

theorem zero_support (R : LocRingSpC) : (DefiningIdeal.zero R).support = Set.univ := by
  apply Set.eq_univ_of_forall
  intro p
  change (DefiningIdeal.zero R).atPoint p ≠ ⊤
  rw [zero_atPoint]
  exact bot_ne_top

theorem nil_eq (h : IsComplexSpace R) : nil R = vanishing R Set.univ := by
  simpa only [nil,zero_support] using
    (theorem_2_37_sheaf h _ (zero_coherent h.coherent)).symm

theorem nil_coherent (h : IsComplexSpace R) : (nil R).IsCoherent := by
  rw [nil_eq h]
  exact theorem_2_163 h (all_analytic R)

theorem nil_values (h : IsComplexSpace R) (s : Sections R.space U) :
    s ∈ (nil R).onOpen U ↔ ∀ p : U, R.value p s = 0 := by
  rw [nil_eq h,vanishing_iff]
  simp

end Reduction

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
