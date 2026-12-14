module

public import ANNS.ChapterI.BinaryOpenPresheaf
public import ANNS.ChapterI.CompactGermShrinking

/-! # Patching primitives after shrinking the overlap -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
open Set Function TopologicalSpace

namespace ANNS.LinearOpenComplex

open LinearOpenPresheaf
universe u v

variable {M : Type u} [TopologicalSpace M]
    (K : ℕ → LinearOpenPresheaf.{u,v} M)
    (δ : ∀ q, Hom (K q) (K (q+1)))
    (hδ : ∀ q W x, (δ (q+1)).component W ((δ q).component W x)=0)
    (hK : ∀ q, (K q).Binary)

def HasPrimitive (p : ℕ) (W : Opens M) (x : (K p).obj W) : Prop :=
  ∃ y : (previousPresheaf K p).obj W, (previousDifferential K δ p).component W y=x

include hδ in
theorem d_previous (p : ℕ) (W : Opens M) (y : (previousPresheaf K p).obj W) :
    (δ p).component W ((previousDifferential K δ p).component W y)=0 :=
  NonnegativeMappingFiber.previousD_square (fun j ↦ (δ j).component W) (fun j ↦ hδ j W) p y

theorem primitive_restrict (p : ℕ) {U V : Opens M} (h : U ≤ V) (x : (K p).obj V)
    (hx : HasPrimitive K δ p V x) : HasPrimitive K δ p U ((K p).restriction U V h x) := by
  obtain ⟨y,rfl⟩ := hx
  exact ⟨(previousPresheaf K p).restriction U V h y,(previousDifferential K δ p).natural U V h y⟩

theorem difference_closed (p : ℕ) {U V W : Opens M} (hu : U ≤ W) (hv : V ≤ W)
    (x : (K (p+1)).obj W) (a : (K p).obj U) (b : (K p).obj V)
    (ha : (δ p).component U a=(K (p+1)).restriction U W hu x)
    (hb : (δ p).component V b=(K (p+1)).restriction V W hv x) :
    (δ p).component (U ⊓ V) ((K p).restriction (U ⊓ V) U inf_le_left a-
      (K p).restriction (U ⊓ V) V inf_le_right b)=0 := by
  rw [map_sub,(δ p).natural,(δ p).natural,ha,hb,(K _).restriction_comp,(K _).restriction_comp,sub_self]

include hδ hK in
theorem primitive_union (p : ℕ) {U V W : Opens M} (hu : U ≤ W) (hv : V ≤ W)
    (x : (K (p+1)).obj W) (a : (K p).obj U) (b : (K p).obj V)
    (ha : (δ p).component U a=(K (p+1)).restriction U W hu x)
    (hb : (δ p).component V b=(K (p+1)).restriction V W hv x)
    (hab : HasPrimitive K δ p (U ⊓ V) ((K p).restriction (U ⊓ V) U inf_le_left a-
      (K p).restriction (U ⊓ V) V inf_le_right b)) :
    HasPrimitive K δ (p+1) (U ⊔ V) ((K (p+1)).restriction (U ⊔ V) W (sup_le hu hv) x) := by
  obtain ⟨y,hy⟩ := hab
  obtain ⟨u,v,huv⟩ := (binary_previous hK p).split U V y
  let d := previousDifferential K δ p
  have he : (K p).restriction (U ⊓ V) U inf_le_left (a-d.component U u)=
      (K p).restriction (U ⊓ V) V inf_le_right (b-d.component V v) := by
    rw [map_sub,map_sub,← d.natural,← d.natural]
    rw [← huv,map_sub] at hy
    rw [sub_eq_iff_eq_add.mp hy.symm]
    unfold d
    abel
  obtain ⟨z,hz,hz'⟩ := (hK p).glue U V _ _ he
  refine ⟨z,?_⟩
  change (δ p).component (U ⊔ V) z=_
  apply (hK (p+1)).sep
  · rw [← (δ p).natural,hz,map_sub,d_previous K δ hδ,sub_zero,ha,(K _).restriction_comp]
  · rw [← (δ p).natural,hz',map_sub,d_previous K δ hδ,sub_zero,hb,(K _).restriction_comp]

include hδ hK in
theorem primitive_union_shrink (p : ℕ) {U V W U' V' R : Opens M}
    (hu : U ≤ W) (hv : V ≤ W) (hu' : U' ≤ U) (hv' : V' ≤ V) (hr : R ≤ U ⊓ V)
    (hsmall : U' ⊓ V' ≤ R) (x : (K (p+1)).obj W) (a : (K p).obj U) (b : (K p).obj V)
    (ha : (δ p).component U a=(K (p+1)).restriction U W hu x)
    (hb : (δ p).component V b=(K (p+1)).restriction V W hv x)
    (hab : HasPrimitive K δ p R ((K p).restriction R (U ⊓ V) hr
      ((K p).restriction (U ⊓ V) U inf_le_left a-(K p).restriction (U ⊓ V) V inf_le_right b))) :
    HasPrimitive K δ (p+1) (U' ⊔ V') ((K (p+1)).restriction (U' ⊔ V') W
      (sup_le (hu'.trans hu) (hv'.trans hv)) x) := by
  apply primitive_union K δ hδ hK p _ _ x ((K p).restriction U' U hu' a) ((K p).restriction V' V hv' b)
  · rw [(δ p).natural,ha,(K _).restriction_comp]
  · rw [(δ p).natural,hb,(K _).restriction_comp]
  · have H := primitive_restrict K δ p hsmall _ hab
    rw [(K _).restriction_comp,map_sub,(K _).restriction_comp,(K _).restriction_comp] at H
    rw [(K _).restriction_comp,(K _).restriction_comp]
    exact H

end ANNS.LinearOpenComplex
