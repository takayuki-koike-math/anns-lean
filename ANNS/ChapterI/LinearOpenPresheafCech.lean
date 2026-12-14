module

public import ANNS.ChapterI.NativeCechForms

/-! # Cech cochains of complex-linear presheaves on actual open sets

The functorial alternating differential is mathlib's cosimplicial
differential. Coefficient maps act on the actual intersection sections.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
open CategoryTheory Set Function TopologicalSpace
open scoped Simplicial BigOperators

namespace ANNS
open NativeCechForms

universe u v v' w

structure LinearOpenPresheaf (M : Type u) [TopologicalSpace M] where
  obj : Opens M → ModuleCat.{v} ℂ
  restriction : ∀ U V : Opens M,U ≤ V → obj V →ₗ[ℂ] obj U
  restriction_refl : ∀ U x,restriction U U le_rfl x=x
  restriction_comp : ∀ U V W hUV hVW x,
    restriction U V hUV (restriction V W hVW x)=restriction U W (hUV.trans hVW) x

namespace LinearOpenPresheaf
variable {M : Type u} [TopologicalSpace M] (P : LinearOpenPresheaf.{u,v} M)
    {ι : Type w} (U : ι → Opens M)

abbrev Cochain (q : ℕ) := ∀ t : Fin (q+1) → ι,P.obj (intersection U t)

def cosimplicial : CosimplicialObject (ModuleCat ℂ) where
  obj n := ModuleCat.of ℂ (P.Cochain U n.len)
  map f := ModuleCat.ofHom
    { toFun c := fun t ↦ P.restriction (intersection U t) (intersection U (t ∘ f.toOrderHom))
        (intersection_le U f.toOrderHom t) (c (t ∘ f.toOrderHom))
      map_add' a b := by funext t; exact map_add _ _ _
      map_smul' z a := by funext t; exact map_smul _ _ _ }
  map_id _ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro c
    funext t
    exact P.restriction_refl _ (c t)
  map_comp _ _ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro c
    funext t
    exact (P.restriction_comp _ _ _ _ _ _).symm

def coboundary (q : ℕ) : P.Cochain U q →ₗ[ℂ] P.Cochain U (q+1) :=
  (_root_.AlgebraicTopology.AlternatingCofaceMapComplex.objD (P.cosimplicial U) q).hom

theorem coboundary_apply (q : ℕ) (c : P.Cochain U q) (t : Fin (q+2) → ι) :
    P.coboundary U q c t=∑ i : Fin (q+2),(-1 : ℤ)^i.val •
      P.restriction (intersection U t) (intersection U (t ∘ i.succAbove))
        (intersection_le U i.succAbove t) (c (t ∘ i.succAbove)) := by
  simp [coboundary,_root_.AlgebraicTopology.AlternatingCofaceMapComplex.objD,
    CosimplicialObject.δ,cosimplicial]
  rfl

theorem coboundary_square (q : ℕ) (c : P.Cochain U q) :
    P.coboundary U (q+1) (P.coboundary U q c)=0 :=
  DFunLike.congr_fun (ModuleCat.hom_ext_iff.mp
    (_root_.AlgebraicTopology.AlternatingCofaceMapComplex.d_squared (P.cosimplicial U) q)) c

def augmentation : P.obj (ambient U) →ₗ[ℂ] P.Cochain U 0 where
  toFun a t := P.restriction (intersection U t) (ambient U) (intersection_le_ambient U t) a
  map_add' a b := by funext t; exact map_add _ _ _
  map_smul' z a := by funext t; exact map_smul _ _ _

theorem augmentation_closed (a : P.obj (ambient U)) : P.coboundary U 0 (P.augmentation U a)=0 := by
  funext t
  rw [coboundary_apply]
  simp only [augmentation,LinearMap.coe_mk,AddHom.coe_mk,P.restriction_comp,Pi.zero_apply]
  change (∑ i : Fin 2,(-1 : ℤ)^i.val •
    P.restriction (intersection U t) (ambient U) (intersection_le_ambient U t) a)=0
  simp [Fin.sum_univ_two]

variable {P} {Q : LinearOpenPresheaf.{u,v'} M}

structure Hom (P : LinearOpenPresheaf.{u,v} M) (Q : LinearOpenPresheaf.{u,v'} M) where
  component : ∀ W,P.obj W →ₗ[ℂ] Q.obj W
  natural : ∀ V W h x,component V (P.restriction V W h x)=Q.restriction V W h (component W x)

namespace Hom
variable (f : Hom P Q)

def cochainMap (q : ℕ) : P.Cochain U q →ₗ[ℂ] Q.Cochain U q where
  toFun c t := f.component (intersection U t) (c t)
  map_add' a b := by funext t; exact map_add _ _ _
  map_smul' z a := by funext t; exact map_smul _ _ _

theorem cochainMap_apply (q : ℕ) (c : P.Cochain U q) (t : Fin (q+1) → ι) :
    cochainMap U f q c t=f.component (intersection U t) (c t) := rfl

theorem cochainMap_coboundary (q : ℕ) (c : P.Cochain U q) :
    cochainMap U f (q+1) (P.coboundary U q c)=Q.coboundary U q (cochainMap U f q c) := by
  funext t
  rw [cochainMap_apply,coboundary_apply,coboundary_apply,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_zsmul,f.natural,cochainMap_apply]

theorem cochainMap_augmentation (a : P.obj (ambient U)) :
    cochainMap U f 0 (P.augmentation U a)=Q.augmentation U (f.component (ambient U) a) := by
  funext t
  exact f.natural _ _ _ a

end Hom
end LinearOpenPresheaf
end ANNS
