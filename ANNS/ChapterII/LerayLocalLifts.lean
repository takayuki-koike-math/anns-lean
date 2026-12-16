module

public import ANNS.ChapterII.CechLeray
public import Mathlib.CategoryTheory.Sites.SheafCohomology.ExactSequences
public import Mathlib.CategoryTheory.Adjunction.Whiskering

/-! # ANNS II.3.80. Local lifting from vanishing of the Yoneda Ext group -/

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

open CategoryTheory.Abelian

set_option maxHeartbeats 800000
attribute [local instance] has_ext

abbrev AbSheaf (X : TopCat.{u}) := Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}

abbrev generator (D : Opens X) : AbSheaf X :=
  (presheafToSheaf _ _).obj ((yoneda.obj D) ⋙ AddCommGrpCat.free)

def freeAdj (X : TopCat.{u}) :=
  (Adjunction.whiskerRight (Opens X)ᵒᵖ AddCommGrpCat.adj).comp
    (sheafificationAdjunction (Opens.grothendieckTopology X) AddCommGrpCat.{u})

def sectionsEquiv (D : Opens X) (F : AbSheaf X) :
    (generator D ⟶ F) ≃ S F.obj D :=
  ((freeAdj X).homEquiv (yoneda.obj D) F).trans yonedaEquiv

theorem sections_naturality (D : Opens X) {F G : AbSheaf X}
    (u : generator D ⟶ F) (v : F ⟶ G) :
    sectionsEquiv D G (u ≫ v) = v.hom.app (op D) (sectionsEquiv D F u) := by
  unfold sectionsEquiv
  simp only [Equiv.trans_apply]
  exact (congrArg yonedaEquiv ((freeAdj X).homEquiv_naturality_right (X := yoneda.obj D) u v)).trans
    (yonedaEquiv_comp _ _)

variable {T : ShortComplex (AbSheaf X)} (h : T.ShortExact)
include h

theorem lift_of_H1_zero (D : Opens X) (hd : Subsingleton (Sheaf.H'.{u} T.X₁ 1 D)) :
    Function.Surjective (T.g.hom.app (op D)) := by
  intro s
  let c := (sectionsEquiv D T.X₃).symm s
  have hz : Subsingleton (Ext.{u} (generator D) T.X₁ 1) := hd
  obtain ⟨z,he⟩ := Ext.covariant_sequence_exact₃ (generator D) h (Ext.mk₀ c)
    (n₁ := 1) rfl (Subsingleton.elim _ _)
  have hm : Ext.homEquiv₀ z ≫ T.g = c := by
    apply (Ext.homEquiv₀.{u}).symm.injective
    change Ext.mk₀ _ = Ext.mk₀ _
    rw [← Ext.mk₀_comp_mk₀,Ext.mk₀_homEquiv₀_apply]
    exact he
  refine ⟨sectionsEquiv D T.X₂ (Ext.homEquiv₀ z),?_⟩
  rw [← sections_naturality,hm]
  exact Equiv.apply_symm_apply _ _

theorem leray_lifts {U : ι → Opens X} (hl : Leray T.X₁ U)
    (n : ℕ) (t : Fin (n+1) → ι) :
    Function.Surjective (T.g.hom.app (op (meet U t))) := by
  by_cases ht : (meet U t : Set X).Nonempty
  · exact lift_of_H1_zero h _ (hl.2 n t ht 1 Nat.one_pos)
  intro s
  refine ⟨0,?_⟩
  apply TopCat.Sheaf.eq_of_locally_eq' T.X₃ (fun _ : PEmpty.{u+1} ↦ ⊥) (meet U t)
    (fun _ ↦ homOfLE bot_le) (fun x hx ↦ (ht ⟨x,hx⟩).elim)
  intro e
  exact e.elim

end OrderedCech

end ANNS.ChapterII
