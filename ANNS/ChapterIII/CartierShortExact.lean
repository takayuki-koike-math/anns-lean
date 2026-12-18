module

public import ANNS.ChapterIII.CartierSequence

/-! # ANNS III.2.67. The short exact sequence of sheaves of units and Cartier divisors -/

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

open OrderedCech OrderedCech.Comparison

theorem principal_hol (u : (Sections R.space U)ˣ) :
    principal R U (holUnits R U u) = 1 := by
  rw [← MonoidHom.mem_ker,kernel]
  exact ⟨u,rfl⟩

def sequence (R : LocRingSpC) : ShortComplex (AbSheaf R.space.toTopCat) :=
  ShortComplex.mk (inclusion R) (project R) (by
    ext U a
    exact congrArg Additive.ofMul (principal_hol (Additive.toMul a)))

theorem shortExact (R : LocRingSpC) : (sequence R).ShortExact := by
  have h := Transition.exact_of_sections (sequence R) (by
    intro U x y he
    apply Additive.toMul.injective
    exact holUnits_injective R U.unop (congrArg Additive.toMul he)) (by
    intro U y hy
    have hm : Additive.toMul y ∈ (principal R U.unop).ker := hy
    rw [kernel] at hm
    obtain ⟨u,hu⟩ := hm
    exact ⟨Additive.ofMul u,congrArg Additive.ofMul hu⟩)
  exact ShortComplex.ShortExact.mk' h.1 h.2 (project_epi R)

end Cartier

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
