module

public import ANNS.ChapterII.CompactThetaNaturality

/-! # ANNS II.3.112. The comparison in degree zero -/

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

def Onto (Z : Set X) (F : AbSheaf X) (n : ℕ) : Prop :=
  ∀ y : Hs (Trace.inv Z F) n, ∃ (V : Opens X) (h : Z ⊆ (V : Set X)) (x : ambient F V n),
    theta h F n x = y

def Detects (Z : Set X) (F : AbSheaf X) (n : ℕ) : Prop :=
  ∀ (V : Opens X) (h : Z ⊆ (V : Set X)) (x : ambient F V n), theta h F n x = 0 →
    ∃ (U : Opens X) (_ : Z ⊆ (U : Set X)) (i : U ≤ V), restriction i x = 0

theorem onto_zero [Trace.PointSeparated Z] (hZ : IsCompact Z) (F : AbSheaf X) : Onto Z F 0 := by
  intro y
  let e := Sheaf.H.equiv₀.{u} (Trace.inv Z F) (isTerminalTop (α := Opens (TopCat.of Z)))
  obtain ⟨V,h,t,he⟩ := sections_onto hZ F (e y)
  refine ⟨V,h,Ext.mk₀ ((sectionsEquiv V F).symm t),?_⟩
  rw [theta_mk,Equiv.apply_symm_apply,he]
  exact e.symm_apply_apply y

theorem detects_zero (Z : Set X) (F : AbSheaf X) : Detects Z F 0 := by
  intro V h x hx
  obtain ⟨f,rfl⟩ := (Ext.mk₀_bijective _ _).2 x
  rw [theta_mk] at hx
  have ht := (map_eq_zero_iff _ (AddEquiv.injective _)).mp hx
  obtain ⟨U,hu,i,hi⟩ := sections_zero h _ ht
  refine ⟨U,hu,i,?_⟩
  rw [restriction,Ext.mk₀_comp_mk₀]
  have hz : sectionsEquiv U F 0 = 0 := by
    have h' := sections_naturality U (𝟙 (generator U)) (0 : generator U ⟶ F)
    rw [Category.id_comp] at h'
    exact h'
  have he := (sectionsEquiv U F).injective ((restriction_zero_degree i f).trans (hi.trans hz.symm))
  rw [he,Ext.mk₀_zero]

end Along

end Comparison

end OrderedCech

end ANNS.ChapterII
