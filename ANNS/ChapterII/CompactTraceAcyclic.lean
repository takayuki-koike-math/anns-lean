module

public import ANNS.ChapterII.CompactGermContraction
public import ANNS.ChapterII.CompactTraceCocycle
public import ANNS.ChapterII.CechGlobalComparison

/-! # ANNS II.3.112. Acyclicity of restricted injectives, using II.3.79 and II.3.115 -/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII

universe u

open scoped Simplicial
open _root_.AlgebraicTopology
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace OrderedCech

variable {X : TopCat.{u}} {ι κ τ : Type u}

namespace Comparison

open HomologicalComplex CategoryTheory.Abelian
attribute [local instance] has_ext
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 150000

namespace Along

variable {F : AbSheaf X} {Z : Set X}

theorem injective_zero [Injective F] {U : ι → Opens X} {n : ℕ}
    (z : Hc F U (n+1)) : z = 0 := by
  obtain ⟨a,ha,rfl⟩ := cl_surj z
  exact (cl_zero_iff a ha).mpr (injective_exact F a ha)

/-- This is acyclicity on the compact subspace. No claim is made that inverse image
preserves injective objects. -/
theorem acyclic [Trace.PointSeparated Z] (hZ : IsCompact Z) (F : AbSheaf X) [Injective F] (n : ℕ) :
    Subsingleton (Hs (Trace.inv Z F) (n+1)) := by
  let : T2Space (TopCat.of Z) := Trace.space_T2 Z
  let : CompactSpace (TopCat.of Z) := isCompact_iff_compactSpace.mp hZ
  let I := Trace.inv Z F
  apply subsingleton_of_forall_eq 0
  intro y
  obtain ⟨z,rfl⟩ := (global_bijective I (n+1)).2 y
  obtain ⟨J,hJ,U,hu,a,rfl⟩ := Trace.global_onto hZ F (n+1) z
  rw [injective_zero a,map_zero,map_zero,map_zero]

end Along

end Comparison

end OrderedCech

end ANNS.ChapterII
