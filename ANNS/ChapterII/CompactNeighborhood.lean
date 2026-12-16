module

public import ANNS.ChapterII.CompactThetaLimit
public import ANNS.ChapterII.CompactThetaShift

/-! # ANNS II.3.112. Comparison isomorphism along a compact subspace -/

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

variable {U V : Opens X} {G : AbSheaf X} {n : ℕ}
open Trace

theorem comparison_surjective (h : Onto Z F n) : Function.Surjective (comparison Z F n) := by
  intro y
  obtain ⟨V,hv,x,rfl⟩ := h y
  let J : Neighborhood Z := ⟨V,hv⟩
  exact ⟨colimit.ι (system Z F n) (op J) x,comparison_apply J x⟩

theorem comparison_injective (h : Detects Z F n) : Function.Injective (comparison Z F n) := by
  apply (injective_iff_map_eq_zero (comparison Z F n).hom).mpr
  intro z hz
  change comparison Z F n z = 0 at hz
  obtain ⟨J,x,rfl⟩ := Concrete.colimit_exists_rep (system Z F n) z
  let V := J.unop
  change comparison Z F n (colimit.ι (system Z F n) (op V) x) = 0 at hz
  rw [comparison_apply] at hz
  obtain ⟨U,hu,i,hi⟩ := h _ V.property x hz
  let K : Neighborhood Z := ⟨U,hu⟩
  let f : K ⟶ V := homOfLE i
  rw [← colimit.w (system Z F n) f.op,ConcreteCategory.comp_apply]
  have he : (system Z F n).map f.op x = 0 := hi
  rw [he,map_zero]

/-- ANNS II.3.112. The argument through dimension shifting only needs compactness
and separation. In particular the finite Leray hypothesis of II.3.111 is redundant. -/
theorem theorem_3_112 [Trace.PointSeparated Z] (hZ : IsCompact Z) (F : AbSheaf X) (n : ℕ) :
    IsIso (comparison Z F n) := by
  have : Mono (comparison Z F n) :=
    (AddCommGrpCat.mono_iff_injective _).mpr (comparison_injective (detects hZ F n))
  have : Epi (comparison Z F n) :=
    (AddCommGrpCat.epi_iff_surjective _).mpr (comparison_surjective (onto hZ F n))
  exact isIso_of_mono_of_epi _

def neighborhoodIso [Trace.PointSeparated Z] (hZ : IsCompact Z) (F : AbSheaf X) (n : ℕ) :
    colimit (system Z F n) ≅ AddCommGrpCat.of (Hs (Trace.inv Z F) n) :=
  have := theorem_3_112 hZ F n
  asIso (comparison Z F n)

/-- ANNS II.3.113, Stacks 09V3. State the separation condition without a typeclass. -/
theorem remark_3_113 (hZ : IsCompact Z)
    (h : ∀ x ∈ Z, ∀ y ∈ Z, x ≠ y → SeparatedNhds ({x} : Set X) {y})
    (F : AbSheaf X) (n : ℕ) : IsIso (comparison Z F n) := by
  let : Trace.PointSeparated Z := ⟨fun x hx y hy e ↦ by
    simpa only [separatedNhds_iff_disjoint,nhdsSet_singleton] using h x hx y hy e⟩
  exact theorem_3_112 hZ F n

end Along

end Comparison

end OrderedCech

end ANNS.ChapterII
