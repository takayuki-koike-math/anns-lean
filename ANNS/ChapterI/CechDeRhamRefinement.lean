module

public import ANNS.ChapterI.CechDeRhamFirstComparison

/-! # Actual refinement maps for the Cech-de Rham double complex

A refinement is an index map together with inclusions of open sets. It acts
by the actual restrictions of forms and commutes with both differentials.
The constant edge uses the literal nonempty tuples, including repeated
indices; empty intersections require no arbitrary values or hypotheses.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
open Set Function TopologicalSpace
open scoped ContDiff Classical

namespace ANNS.CechDeRham
open OpenEuclideanForms OpenFormRestriction

variable {E ι κ F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]

structure Refinement (U : ι → Opens E) (V : κ → Opens E) where
  index : κ → ι
  subset : ∀ i,V i ≤ U (index i)

namespace Refinement
variable {U : ι → Opens E} {V : κ → Opens E} (R : Refinement U V)

omit [NormedSpace ℝ E] in
theorem intersection_le {q : ℕ} (t : Fin (q+1) → κ) : intersection V t ≤ intersection U (R.index ∘ t) :=
  fun _ hx i ↦ R.subset (t i) (hx i)

omit [NormedSpace ℝ E] in
include R in
theorem ambient_le : ambient V ≤ ambient U := by
  intro x hx
  obtain ⟨i,hi⟩ := Opens.mem_iSup.mp hx
  exact Opens.mem_iSup.mpr ⟨R.index i,R.subset i hi⟩

def forms (p q : ℕ) : Cochain (F := F) U p q →ₗ[ℂ] Cochain (F := F) V p q where
  toFun a t := restriction (intersection V t) (intersection U (R.index ∘ t)) (R.intersection_le t)
    (a (R.index ∘ t))
  map_add' a b := by funext t; exact map_add _ _ _
  map_smul' z a := by
    funext t
    change restriction _ _ _ (z • a (R.index ∘ t))=z • restriction _ _ _ (a (R.index ∘ t))
    exact map_smul _ _ _

theorem forms_apply (p q : ℕ) (a : Cochain (F := F) U p q)
    (t : Fin (q+1) → κ) {x : E} (hx : x ∈ intersection V t) :
    R.forms p q a t x=a (R.index ∘ t) x :=
  restriction_apply _ _ (R.intersection_le t) _ hx

theorem forms_differential (p q : ℕ) (a : Cochain (F := F) U p q) :
    R.forms (p+1) q (differential U p q a)=differential V p q (R.forms p q a) := by
  funext t
  exact (restriction_d _ _ (R.intersection_le t) _).symm

theorem forms_coboundary (p q : ℕ) (a : Cochain (F := F) U p q) :
    R.forms p (q+1) (coboundary U p q a)=coboundary V p q (R.forms p q a) := by
  funext t
  apply ext_of_eqOn (intersection V t)
  intro x hx
  rw [R.forms_apply p (q+1) _ t hx,
    coboundary_apply_at U p q a (R.index ∘ t) (R.intersection_le t hx),
    coboundary_apply_at V p q _ t hx]
  apply Finset.sum_congr rfl
  intro i _
  rw [R.forms_apply p q a _ (CechDeRham.intersection_le V i.succAbove t hx)]
  rfl

def globalForms (p : ℕ) : Space (F := F) (ambient U) p →ₗ[ℂ] Space (F := F) (ambient V) p :=
  restriction _ _ R.ambient_le

theorem forms_augmentation (p : ℕ) (a : Space (F := F) (ambient U) p) :
    R.forms p 0 (augmentation U p a)=augmentation V p (R.globalForms p a) := by
  funext t
  apply ext_of_eqOn (intersection V t)
  intro x hx
  rw [R.forms_apply p 0 _ t hx,augmentation_apply U p a _ (R.intersection_le t hx),
    augmentation_apply V p _ t hx]
  exact (restriction_apply _ _ R.ambient_le a (intersection_le_ambient V t hx)).symm

def tuple {q : ℕ} (t : NonemptyTuple V q) : NonemptyTuple U q :=
  ⟨R.index ∘ t.val,by obtain ⟨x,hx⟩ := t.property; exact ⟨x,fun i ↦ R.subset _ (hx i)⟩⟩

def constants (q : ℕ) : ConstantCochain (F := F) U q →ₗ[ℂ] ConstantCochain (F := F) V q where
  toFun a t := a (R.tuple t)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem forms_constantCochain (q : ℕ) (a : ConstantCochain (F := F) U q) :
    R.forms 0 q (constantCochain U q a)=constantCochain V q (R.constants q a) := by
  funext t
  apply ext_of_eqOn (intersection V t)
  intro x hx
  let s : NonemptyTuple V q := ⟨t,⟨x,hx⟩⟩
  rw [R.forms_apply 0 q _ t hx]
  change constantCochain U q a (R.tuple s).val x=constantCochain V q (R.constants q a) s.val x
  rw [constantCochain_apply U q a (R.tuple s),constantCochain_apply V q _ s]
  rw [constantForm,constantForm,
    pack_apply_mem (intersection U (R.tuple s).val) _ _ (R.intersection_le t hx),
    pack_apply_mem (intersection V s.val) _ _ hx]
  rfl

theorem constants_coboundary (q : ℕ) (a : ConstantCochain (F := F) U q) :
    R.constants (q+1) (constantCoboundary U q a)=constantCoboundary V q (R.constants q a) := by
  apply constantCochain_injective V (q+1)
  rw [← R.forms_constantCochain,constantCochain_coboundary,R.forms_coboundary,
    R.forms_constantCochain,constantCochain_coboundary]

end Refinement
end ANNS.CechDeRham
