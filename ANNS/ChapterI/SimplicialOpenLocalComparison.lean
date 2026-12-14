module

public import ANNS.ChapterI.SimplicialOpenAugmentation
public import ANNS.ChapterI.SimplicialOpenMaps
public import ANNS.ChapterI.SimplicialCohomologyFunctor

/-! # Local-to-global comparison of actual small simplicial cochains

Local comparison is required in every degree on each finite intersection;
local positive cohomology need not vanish. The proved mapping-fiber
criterion uses the actual exact augmented Cech rows of small cochains.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
open Set Function CategoryTheory TopologicalSpace
open scoped Simplicial

namespace ANNS.SimplicialOpen
open SimplicialCochains NativeCechForms

universe u v
variable {M : Type u} [TopologicalSpace M] {X Y : SSet.{u}}
    (zX : X ⟶ SmallSingular.singular M) (zY : Y ⟶ SmallSingular.singular M)
    (f : X ⟶ Y) (hf : zX=f ≫ zY)
    {κ : Type v} (U : κ → Opens M)

theorem localized_comparison_bijective (hX : SmallOn zX U) (hY : SmallOn zY U)
    (hloc : ∀ p (t : Fin (p+1) → κ) q,
      Bijective (cohomologyPullback ℂ (localizedMap zX zY f hf (intersection U t)) q)) (q : ℕ) :
    Bijective (cohomologyPullback ℂ (localizedMap zX zY f hf (ambient U)) q) := by
  have h := LinearOpenComplex.localMap_bijective_of_intersections
    (presheaf zY) (presheaf zX) (differential zY) (differential zX)
    (differential_square zY) (differential_square zX)
    (comparison zX zY f hf) (comparison_d zX zY f hf) U
    (augmentationExact zY U hY) (augmentationExact zX U hX)
    (rowsExact zY U) (rowsExact zX U) (by intro p t k; exact hloc p t k) q
  exact h

theorem localized_top (z : X ⟶ SmallSingular.singular M) : localized z ⊤=⊤ := by
  ext a s
  simp only [mem_localized_iff]
  change (∀ x,(z.app a s).down.hom x ∈ (⊤ : Opens M)) ↔ True
  simp

def wholeIso (z : X ⟶ SmallSingular.singular M) : (localized z ⊤ : SSet) ≅ X :=
  (SSet.Subcomplex.eqToIso (localized_top z)) ≪≫ SSet.Subcomplex.topIso X

theorem wholeIso_natural :
    (wholeIso zX).hom ≫ f=localizedMap zX zY f hf ⊤ ≫ (wholeIso zY).hom := rfl

theorem comparison_bijective (hX : SmallOn zX U) (hY : SmallOn zY U) (hcover : ambient U=⊤)
    (hloc : ∀ p (t : Fin (p+1) → κ) q,
      Bijective (cohomologyPullback ℂ (localizedMap zX zY f hf (intersection U t)) q)) (q : ℕ) :
    Bijective (cohomologyPullback ℂ f q) := by
  have h := localized_comparison_bijective zX zY f hf U hX hY hloc q
  rw [hcover] at h
  apply cohomologyPullback_bijective_of_square ℂ (wholeIso zX).symm (wholeIso zY).symm f
    (localizedMap zX zY f hf ⊤) _ q h
  ext a : 1
  apply ConcreteCategory.hom_ext
  intro s
  rfl

end ANNS.SimplicialOpen
