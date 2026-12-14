module

public import ANNS.ChapterI.IntegralSimplicialOpenAugmentation
public import ANNS.ChapterI.IntegralSimplicialOpenMaps
public import ANNS.ChapterI.IntegralSimplicialCohomologyFunctor

/-! # Local-to-global comparison F of actual small simplicial cochains

Local comparison F is required in every degree on each finite intersection;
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

namespace ANNS.Integral.SimplicialOpen
open ANNS.Integral.SimplicialCochains NativeCechForms

universe u v w
variable (F : Type w) [AddCommGroup F]
variable {M : Type u} [TopologicalSpace M] {X Y : SSet.{u}}
    (zX : X ⟶ SmallSingular.singular M) (zY : Y ⟶ SmallSingular.singular M)
    (f : X ⟶ Y) (hf : zX=f ≫ zY)
    {κ : Type v} (U : κ → Opens M)

theorem localized_comparison_bijective (hX : SmallOn zX U) (hY : SmallOn zY U)
    (hloc : ∀ p (t : Fin (p+1) → κ) q,
      Bijective (cohomologyPullback F (localizedMap zX zY f hf (intersection U t)) q)) (q : ℕ) :
    Bijective (cohomologyPullback F (localizedMap zX zY f hf (ambient U)) q) := by
  have h := LinearOpenComplex.localMap_bijective_of_intersections
    (presheaf F zY) (presheaf F zX) (differential F zY) (differential F zX)
    (differential_square F zY) (differential_square F zX)
    (comparison F zX zY f hf) (comparison_d F zX zY f hf) U
    (augmentationExact F zY U hY) (augmentationExact F zX U hX)
    (rowsExact F zY U) (rowsExact F zX U) (by intro p t k; exact hloc p t k) q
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
      Bijective (cohomologyPullback F (localizedMap zX zY f hf (intersection U t)) q)) (q : ℕ) :
    Bijective (cohomologyPullback F f q) := by
  have h := localized_comparison_bijective F zX zY f hf U hX hY hloc q
  rw [hcover] at h
  apply cohomologyPullback_bijective_of_square F (wholeIso zX).symm (wholeIso zY).symm f
    (localizedMap zX zY f hf ⊤) _ q h
  ext a : 1
  apply ConcreteCategory.hom_ext
  intro s
  rfl

end ANNS.Integral.SimplicialOpen
