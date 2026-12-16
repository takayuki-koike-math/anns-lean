module

public import ANNS.ChapterII.CechDirectLimit
public import ANNS.ChapterII.SheafCohomology
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic

/-! # ANNS II.3.78. Leray covers with the actual Ext groups of the sheaf -/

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

set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 1200000

variable (F : X.Sheaf AddCommGrpCat.{u}) (U : ι → Opens X)

theorem has_ext (X : TopCat.{u}) : HasExt.{u} (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}) :=
  IsGrothendieckAbelian.hasExt _

attribute [local instance] has_ext

def Leray : Prop := iSup U = ⊤ ∧
  ∀ (q : ℕ) (t : Fin (q+1) → ι), (meet U t : Set X).Nonempty →
    ∀ r : ℕ, 0 < r → Subsingleton (Sheaf.H'.{u} F r (meet U t))

theorem injective_leray [Injective F] (h : iSup U = ⊤) : Leray F U := by
  refine ⟨h,?_⟩
  intro q t ht r hr
  cases r with
  | zero => exact (Nat.lt_irrefl _ hr).elim
  | succ r => exact subsingleton_of_forall_eq 0 fun x ↦ Abelian.Ext.eq_zero_of_injective x

def sheafZero : AddCommGrpCat.of (Sheaf.H.{u} F 0) ≅ F.obj.obj (op ⊤) := by
  let e := Sheaf.H.equiv₀.{u} F (isTerminalTop (α := Opens X))
  refine ⟨AddCommGrpCat.ofHom e.toAddMonoidHom,AddCommGrpCat.ofHom e.symm.toAddMonoidHom,?_,?_⟩
  · ext x; exact e.symm_apply_apply x
  · ext x; exact e.apply_symm_apply x

end OrderedCech

end ANNS.ChapterII
