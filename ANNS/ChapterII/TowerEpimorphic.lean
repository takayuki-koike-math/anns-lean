module

public import ANNS.ChapterII.TowerDerivedLimit

/-! # ANNS II.3.119. Injective towers have split epimorphic transitions -/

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

theorem toConst_mono (n : ℕᵒᵖ) (B : AddCommGrpCat.{u}) :
    Mono (((evaluationAdjunctionRight AddCommGrpCat.{u} n).homEquiv B
      ((CategoryTheory.Functor.const ℕᵒᵖ).obj B)).symm (𝟙 B)) := by
  apply +allowSynthFailures NatTrans.mono_of_mono_app
  intro j
  unfold evaluationAdjunctionRight
  rw [Adjunction.mkOfHomEquiv_homEquiv]
  change Mono (Sigma.desc (fun _ : n ⟶ j ↦ (𝟙 B) ≫ 𝟙 B))
  by_cases h : Nonempty (n ⟶ j)
  · let r := Sigma.ι (fun _ : n ⟶ j ↦ B) h.some
    have hr : Sigma.desc (fun _ : n ⟶ j ↦ (𝟙 B) ≫ 𝟙 B) ≫ r = 𝟙 _ := by
      ext i : 1
      simp [r,Subsingleton.elim i h.some]
    exact mono_of_mono_fac hr
  · have : IsEmpty (n ⟶ j) := not_nonempty_iff.mp h
    constructor
    intro Y f g _
    have e : IsZero (∐ fun _ : n ⟶ j ↦ B) := by
      rw [IsZero.iff_id_eq_zero]
      ext i : 1
      exact isEmptyElim i
    exact e.eq_of_tgt f g

theorem transition_surjective (A : objects.{u}) [Injective A] {m n : ℕᵒᵖ} (i : m ⟶ n) :
    Function.Surjective (A.map i) := by
  let C := (CategoryTheory.Functor.const ℕᵒᵖ).obj (A.obj n)
  let adj := evaluationAdjunctionRight AddCommGrpCat.{u} n
  let f := (adj.homEquiv (A.obj n) A).symm (𝟙 (A.obj n))
  let g := (adj.homEquiv (A.obj n) C).symm (𝟙 (A.obj n))
  have : Mono g := toConst_mono n _
  let k := Injective.factorThru f g
  have e := congrArg (adj.homEquiv (A.obj n) A) (Injective.comp_factorThru f g)
  rw [adj.homEquiv_naturality_right] at e
  unfold g f at e
  rw [Equiv.apply_symm_apply,Equiv.apply_symm_apply,Category.id_comp] at e
  have he : k.app n = 𝟙 _ := e
  have h : k.app m ≫ A.map i = 𝟙 _ := by
    rw [← k.naturality,he,Category.comp_id]
    rfl
  exact fun y ↦ ⟨k.app m y,ConcreteCategory.congr_hom h y⟩

end Towers

end Comparison

end OrderedCech

end ANNS.ChapterII
