module

public import ANNS.ChapterII.CechRefinementInjective

/-! # ANNS Exercise II.3(iv) and (v). Consequences of refinement-compatible comparisons -/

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

variable {U : ι → Opens X} {V : κ → Opens X} {W : τ → Opens X}

attribute [local instance] has_ext

variable (F : X.Sheaf AddCommGrpCat.{u}) (q : ℕ) (r : Refinement U V)
    (a : group F.obj q U ⟶ AddCommGrpCat.of (Sheaf.H.{u} F q))
    (b : group F.obj q V ⟶ AddCommGrpCat.of (Sheaf.H.{u} F q))

theorem exercise_II_3_iv (comm : pullH F.obj q r ≫ b = a) (ha : Function.Injective a) :
    Function.Injective (pullH F.obj q r) := by
  intro x y h
  apply ha
  rw [← comm,ConcreteCategory.comp_apply,ConcreteCategory.comp_apply,h]

theorem exercise_II_3_v_of_comparison (comm : pullH F.obj q r ≫ b = a)
    (comparison : Leray F U → IsIso a) (h : Leray F U) :
    Function.Injective (pullH F.obj q r) := by
  let := comparison h
  exact exercise_II_3_iv F q r a b comm ((AddCommGrpCat.mono_iff_injective a).mp inferInstance)

theorem exercise_II_3_v_zero (hu : iSup U = ⊤) (hv : iSup V = ⊤) :
    Function.Injective (pullH F.obj 0 r) := by
  exact exercise_II_3_iv F 0 r _ _ (comparisonZero_refine F hu hv r)
    ((AddCommGrpCat.mono_iff_injective _).mp inferInstance)

end OrderedCech

end ANNS.ChapterII
