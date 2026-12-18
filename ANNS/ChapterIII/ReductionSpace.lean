module

public import ANNS.ChapterIII.NilradicalSheaf

/-! # ANNS III.2.38. Canonical reduced subspaces, their underlying topology and their local rings -/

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

abbrev object (R : LocRingSpC) := (nil R).object

abbrev inclusion (R : LocRingSpC) := (nil R).inclusionMap

def topology (R : LocRingSpC) : (object R).space ≃ₜ R.space where
  toFun := (nil R).j
  invFun := fun x ↦ ⟨x,by rw [all_points]; exact Set.mem_univ _⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_subtypeVal
  continuous_invFun := continuous_id.subtype_mk _

theorem topology_apply (p : (object R).space) :
    topology R p = (inclusion R).val.base p := rfl

def localRing (p : (object R).space) :
    (LocalRing R (topology R p) ⧸ (⊥ : Ideal (LocalRing R (topology R p))).radical) ≃+*
      LocalRing (object R) p :=
  Ideal.quotEquivOfEq (atPoint (R := R) (topology R p)).symm |>.trans
    ((nil R).stalkQuotient p)

theorem reduced (R : LocRingSpC) : Reduced (object R) := by
  apply (nil R).reduced_iff.mpr
  intro p
  rw [atPoint]
  exact Ideal.radical_isRadical _

theorem complex (h : IsComplexSpace R) : IsComplexSpace (object R) :=
  (nil R).closed_space h (nil_coherent h).1

theorem definition_2_38 (h : IsComplexSpace R) :
    (nil R).IsCoherent ∧ IsComplexSpace (object R) ∧ Reduced (object R) ∧
      Nonempty ((object R).space ≃ₜ R.space) ∧
      Nonempty ((TopCat.Sheaf.pullback CommRingCat (nil R).j).obj (nil R).quotient ≅
        (object R).space.sheaf) :=
  ⟨nil_coherent h,complex h,reduced R,⟨topology R⟩,(nil R).formula_156.2.1⟩

theorem canonical (h : IsComplexSpace R) (hA : AnalyticSubset R A) :
    (vanishing R A).support = A ∧ IsComplexSpace (vanishing R A).object ∧
      Reduced (vanishing R A).object ∧
      Nonempty ((TopCat.Sheaf.pullback CommRingCat (vanishing R A).j).obj
        (vanishing R A).quotient ≅ (vanishing R A).object.space.sheaf) :=
  ⟨support_vanishing hA,(vanishing R A).closed_space h (theorem_2_163 h hA).1,
    (vanishing R A).reduced_iff.mpr fun p ↦ vanishing_radical R A p.val,
    (vanishing R A).formula_156.2.1⟩

end Reduction

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
