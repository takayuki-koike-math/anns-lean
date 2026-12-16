module

public import ANNS.ChapterII.CechCalculus
public import Mathlib.CategoryTheory.Limits.Preserves.Limits

/-! # ANNS II.3.119. Sectionwise limits and the canonical map in every degree -/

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

namespace Towers

variable {J : Type u} [SmallCategory J]

abbrev atOpen (U : Opens X) : AbSheaf X ⥤ AddCommGrpCat.{u} :=
  sheafToPresheaf _ _ ⋙ (CategoryTheory.evaluation _ _).obj (op U)

abbrev cohom (X : TopCat.{u}) (n : ℕ) : AbSheaf X ⥤ AddCommGrpCat.{u} :=
  Sheaf.functorH (Opens.grothendieckTopology X) n

def zeroIso (X : TopCat.{u}) : cohom X 0 ≅ atOpen (⊤ : Opens X) :=
  NatIso.ofComponents (fun F ↦ sheafZero F) (by
    intro F G f
    apply ConcreteCategory.hom_ext
    intro x
    exact (Sheaf.H.equiv₀_naturality (isTerminalTop (α := Opens X)) f x).symm)

variable (D : J ⥤ AbSheaf X)

/-- Equation (87), in fact for any small diagram. -/
def equation_87 (U : Opens X) :
    (limit D).obj.obj (op U) ≅ limit (D ⋙ atOpen U) :=
  preservesLimitIso (atOpen U) D

def canonical (n : ℕ) : AddCommGrpCat.of (Hs (limit D) n) ⟶ limit (D ⋙ cohom X n) :=
  limit.post D (cohom X n)

theorem canonical_proj (n : ℕ) (j : J) :
    canonical D n ≫ limit.π (D ⋙ cohom X n) j = (cohom X n).map (limit.π D j) :=
  limit.post_π D (cohom X n) j

theorem remark_3_119_zero : IsIso (canonical D 0) := by
  have : PreservesLimit D (cohom X 0) := preservesLimit_of_natIso _ (zeroIso X).symm
  have he : canonical D 0 = (preservesLimitIso (cohom X 0) D).hom := by
    apply limit.hom_ext
    intro j
    rw [canonical_proj,preservesLimitIso_hom_π]
  rw [he]
  infer_instance

end Towers

end Comparison

end OrderedCech

end ANNS.ChapterII
