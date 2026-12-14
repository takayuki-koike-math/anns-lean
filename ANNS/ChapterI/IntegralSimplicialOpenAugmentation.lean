module

public import ANNS.ChapterI.IntegralSimplicialOpenCech

/-! # Actual small simplicial cochains have exact augmented Cech rows

The sole support hypothesis says that each relevant simplex lies in one
member of the cover. It is automatic for the actual small subcomplex.
All gluing and injectivity conclusions are proved from functions on simplices.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
open Set Function CategoryTheory TopologicalSpace
open scoped Simplicial

namespace ANNS.Integral.SimplicialOpen
open ANNS.Integral.SimplicialCochains NativeCechForms

universe u v w
variable (F : Type w) [AddCommGroup F]
variable {M : Type u} [TopologicalSpace M] {X : SSet.{u}}
    (z : X ⟶ SmallSingular.singular M) {κ : Type v} (U : κ → Opens M)

def SmallOn : Prop := ∀ a (s : X.obj a),s ∈ (localized z (ambient U)).obj a →
  ∃ i,s ∈ (localized z (U i)).obj a

theorem union_eq_localized (h : SmallOn z U) :
    CechSimplicial.union (localized z ∘ U)=localized z (ambient U) := by
  apply le_antisymm
  · apply iSup_le
    intro i
    exact localized_mono z (le_iSup U i)
  · intro a s hs
    obtain ⟨i,hi⟩ := h a s hs
    exact (le_iSup (localized z ∘ U) i) a hi

def ambientEquiv (h : SmallOn z U) (q : ℕ) : (presheaf F z q).obj (ambient U) ≃ₗ[ℤ]
    Cochain (CechSimplicial.union (localized z ∘ U) : SSet) F q :=
  cochainIso F (SSet.Subcomplex.eqToIso (union_eq_localized z U h)) q

theorem cechEquiv_augmentation (h : SmallOn z U) (q : ℕ) (c : (presheaf F z q).obj (ambient U)) :
    cechEquiv F z U q 0 ((presheaf F z q).augmentation U c)=
      CechSimplicial.augmentation (localized z ∘ U) F q (ambientEquiv F z U h q c) := by
  funext t s
  rfl

theorem augmentationExact (h : SmallOn z U) (q : ℕ) : (presheaf F z q).AugmentationExact U := by
  constructor
  · intro a b hab
    apply (ambientEquiv F z U h q).injective
    apply CechSimplicial.augmentation_injective
    rw [← cechEquiv_augmentation F z U h,← cechEquiv_augmentation F z U h,hab]
  · ext c
    constructor
    · rintro ⟨a,rfl⟩
      exact (presheaf F z q).augmentation_closed U a
    · intro hc
      have he : CechSimplicial.coboundary (localized z ∘ U) F q 0 (cechEquiv F z U q 0 c)=0 := by
        rw [← cechEquiv_coboundary F,show (presheaf F z q).coboundary U 0 c=0 from hc,map_zero]
      let b := CechSimplicial.descend (localized z ∘ U) F q (cechEquiv F z U q 0 c)
      refine ⟨(ambientEquiv F z U h q).symm b,?_⟩
      apply (cechEquiv F z U q 0).injective
      rw [cechEquiv_augmentation F z U h,LinearEquiv.apply_symm_apply]
      exact CechSimplicial.augmentation_descend (localized z ∘ U) F q _ he

end ANNS.Integral.SimplicialOpen
