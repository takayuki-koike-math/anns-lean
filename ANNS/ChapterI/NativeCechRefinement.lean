module

public import ANNS.ChapterI.NativeCechDifferential

/-! # Actual cover refinements for native bundle-valued Cech forms

The maps are actual restrictions of dependent tangent forms. They commute
with both the connection and Cech differentials and with augmentation.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
open Set Function TopologicalSpace Bundle
open scoped ContDiff Manifold

namespace ANNS.NativeCechForms
open BundleConnection.Primal

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {r : ℕ} {B : M → Type*} [∀ x,NormedAddCommGroup (B x)]
    [∀ x,NormedSpace ℝ (B x)] [∀ x,NormedSpace ℂ (B x)] [∀ x,IsScalarTower ℝ ℂ (B x)]
    [TopologicalSpace (TotalSpace (Fin r → ℂ) B)] [FiberBundle (Fin r → ℂ) B]
    [VectorBundle ℂ (Fin r → ℂ) B]
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin r → ℂ) B)
    {ι κ ν : Type*}

structure Refinement (U : ι → Opens M) (V : κ → Opens M) where
  index : κ → ι
  subset : ∀ i,V i ≤ U (index i)

namespace Refinement
variable {U : ι → Opens M} {V : κ → Opens M} {W : ν → Opens M} (R : Refinement U V)

theorem intersection_le {q : ℕ} (t : Fin (q+1) → κ) :
    intersection V t ≤ intersection U (R.index ∘ t) := fun _ hx i ↦ R.subset (t i) (hx i)

include R in
theorem ambient_le : ambient V ≤ ambient U := by
  intro x hx
  obtain ⟨i,hi⟩ := Opens.mem_iSup.mp hx
  exact Opens.mem_iSup.mpr ⟨R.index i,R.subset i hi⟩

def forms (p q : ℕ) : Cochain A U p q →ₗ[ℂ] Cochain A V p q where
  toFun a t := Open.restriction A (intersection V t) (intersection U (R.index ∘ t))
    (R.intersection_le t) (a (R.index ∘ t))
  map_add' a b := by funext t; exact map_add _ _ _
  map_smul' z a := by
    funext t
    change Open.restriction A _ _ _ (z • a (R.index ∘ t))=
      z • Open.restriction A _ _ _ (a (R.index ∘ t))
    exact map_smul _ _ _

theorem forms_apply (p q : ℕ) (a : Cochain A U p q) (t : Fin (q+1) → κ)
    {x : M} (hx : x ∈ intersection V t) :
    (R.forms A p q a t).val x=(a (R.index ∘ t)).val x :=
  Open.restriction_apply A _ _ (R.intersection_le t) _ hx

theorem forms_coboundary (p q : ℕ) (a : Cochain A U p q) :
    R.forms A p (q+1) (coboundary A U p q a)=coboundary A V p q (R.forms A p q a) := by
  funext t
  apply Open.ext A
  intro x hx
  rw [R.forms_apply A p (q+1) _ t hx,
    coboundary_apply_at A U p q a (R.index ∘ t) (R.intersection_le t hx),
    coboundary_apply_at A V p q _ t hx]
  apply Finset.sum_congr rfl
  intro i _
  rw [R.forms_apply A p q a _ (NativeCechForms.intersection_le V i.succAbove t hx)]
  rfl

def globalForms (p : ℕ) : Open.Space A (ambient U) p →ₗ[ℂ] Open.Space A (ambient V) p :=
  Open.restriction A _ _ R.ambient_le

theorem forms_augmentation (p : ℕ) (a : Open.Space A (ambient U) p) :
    R.forms A p 0 (augmentation A U p a)=augmentation A V p (R.globalForms A p a) := by
  funext t
  apply Open.ext A
  intro x hx
  rw [R.forms_apply A p 0 _ t hx,augmentation_apply A U p a _ (R.intersection_le t hx),
    augmentation_apply A V p _ t hx]
  exact (Open.restriction_apply A _ _ R.ambient_le a (intersection_le_ambient V t hx)).symm

def identity (U : ι → Opens M) : Refinement U U := ⟨id,fun _ ↦ le_rfl⟩

def comp (S : Refinement V W) : Refinement U W :=
  ⟨R.index ∘ S.index,fun i ↦ (S.subset i).trans (R.subset (S.index i))⟩

theorem forms_identity (p q : ℕ) (a : Cochain A U p q) : (identity U).forms A p q a=a := by
  funext t
  exact Open.restriction_refl A (intersection U t) (a t)

theorem forms_comp (S : Refinement V W) (p q : ℕ) (a : Cochain A U p q) :
    (R.comp S).forms A p q a=S.forms A p q (R.forms A p q a) := by
  funext t
  exact (Open.restriction_comp A (intersection W t) (intersection V (S.index ∘ t))
    (intersection U (R.index ∘ S.index ∘ t)) (S.intersection_le t)
    (R.intersection_le (S.index ∘ t)) (a (R.index ∘ S.index ∘ t))).symm

variable [VectorBundle ℝ (Fin r → ℂ) B] [ContMDiffVectorBundle ∞ (Fin r → ℂ) B 𝓘(ℝ,E)]
    (Γ : BundleConnection.PrimalAtlas A)

theorem forms_differential (p q : ℕ) (a : Cochain A U p q) :
    R.forms A (p+1) q (differential A Γ U p q a)=differential A Γ V p q (R.forms A p q a) := by
  funext t
  exact Open.restriction_d A Γ _ _ (R.intersection_le t) _

theorem globalForms_d (p : ℕ) (a : Open.Space A (ambient U) p) :
    R.globalForms A (p+1) (Open.d A Γ (ambient U) p a)=
      Open.d A Γ (ambient V) p (R.globalForms A p a) :=
  Open.restriction_d A Γ _ _ R.ambient_le a

end Refinement
end ANNS.NativeCechForms
