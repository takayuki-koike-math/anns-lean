module

public import ANNS.ChapterI.CechDeRhamRows

/-! # The horizontal edge is the actual global smooth-form space

Degree-zero Cech cocycles glue uniquely to smooth forms on the open union.
The resulting linear equivalence commutes with the actual exterior
derivative. This identifies the horizontal edge without an extra descent
assumption or a supplied gluing map.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter TopologicalSpace
open scoped ContDiff Manifold Topology Classical

namespace ANNS.CechDeRham
open OpenEuclideanForms OpenFormRestriction

variable {E ι F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
    (U : ι → Opens E)

def augmentation (p : ℕ) : Space (F := F) (ambient U) p →ₗ[ℂ] Cochain (F := F) U p 0 where
  toFun a t := restriction (intersection U t) (ambient U) (intersection_le_ambient U t) a
  map_add' a b := by funext t; exact map_add _ _ _
  map_smul' z a := by
    funext t
    change restriction _ _ _ (z • a)=z • restriction _ _ _ a
    exact map_smul _ _ _

theorem augmentation_apply (p : ℕ) (a : Space (F := F) (ambient U) p)
    (t : Fin 1 → ι) {x : E} (hx : x ∈ intersection U t) :
    augmentation U p a t x=a x :=
  restriction_apply (intersection U t) (ambient U) (intersection_le_ambient U t) a hx

theorem augmentation_closed (p : ℕ) (a : Space (F := F) (ambient U) p) :
    coboundary U p 0 (augmentation U p a)=0 := by
  funext t
  apply ext_of_eqOn (intersection U t)
  intro x hx
  rw [coboundary_apply_at U p 0 _ t hx,Fin.sum_univ_two]
  rw [augmentation_apply U p a _ (intersection_le U _ t hx),
    augmentation_apply U p a _ (intersection_le U _ t hx)]
  simp

theorem augmentation_injective (p : ℕ) : Injective (augmentation (F := F) U p) := by
  intro a b he
  apply ext_of_eqOn (ambient U)
  intro x hx
  obtain ⟨i,hi⟩ := TopologicalSpace.Opens.mem_iSup.mp hx
  have hxt : x ∈ intersection U (fun _ : Fin 1 ↦ i) := fun _ ↦ hi
  have h := congrArg (fun c : Cochain (F := F) U p 0 ↦ c (fun _ ↦ i) x) he
  simpa only [augmentation_apply U p _ _ hxt] using h

theorem zero_cocycle_agree (p : ℕ) (c : Cochain (F := F) U p 0)
    (hc : coboundary U p 0 c=0) (i j : ι) {x : E} (hi : x ∈ U i) (hj : x ∈ U j) :
    c (fun _ ↦ i) x=c (fun _ ↦ j) x := by
  let t : Fin 2 → ι := ![i,j]
  have hx : x ∈ intersection U t := by intro k; fin_cases k <;> assumption
  have h0 : t ∘ (0 : Fin 2).succAbove=(fun _ : Fin 1 ↦ j) := by ext k; fin_cases k; rfl
  have h1 : t ∘ (1 : Fin 2).succAbove=(fun _ : Fin 1 ↦ i) := by ext k; fin_cases k; rfl
  have h := congrArg (fun a : Cochain (F := F) U p 1 ↦ a t x) hc
  rw [coboundary_apply_at U p 0 c t hx,Fin.sum_univ_two] at h
  rw [congrArg (fun s : Fin 1 → ι ↦ c s x) h0,congrArg (fun s : Fin 1 → ι ↦ c s x) h1] at h
  simp only [Fin.val_zero,pow_zero,one_smul,Fin.val_one,pow_one,neg_one_smul] at h
  exact (sub_eq_zero.mp (by simpa only [sub_eq_add_neg,Pi.zero_apply,OpenEuclideanForms.zero_apply] using h)).symm

def selectedIndex (x : E) (hx : x ∈ ambient U) : ι :=
  (TopologicalSpace.Opens.mem_iSup.mp hx).choose

omit [NormedSpace ℝ E] in
theorem selectedIndex_mem (x : E) (hx : x ∈ ambient U) : x ∈ U (selectedIndex U x hx) :=
  (TopologicalSpace.Opens.mem_iSup.mp hx).choose_spec

def gluedFunction (p : ℕ) (c : Cochain (F := F) U p 0) (x : E) : E [⋀^Fin p]→L[ℝ] F :=
  if hx : x ∈ ambient U then c (fun _ ↦ selectedIndex U x hx) x else 0

theorem gluedFunction_eq (p : ℕ) (c : Cochain (F := F) U p 0)
    (hc : coboundary U p 0 c=0) (i : ι) {x : E} (hx : x ∈ U i) :
    gluedFunction U p c x=c (fun _ ↦ i) x := by
  have hxW : x ∈ ambient U := (le_iSup U i) hx
  rw [gluedFunction,dite_eq_left hxW]
  exact zero_cocycle_agree U p c hc _ i (selectedIndex_mem U x hxW) hx

theorem gluedFunction_smooth (p : ℕ) (c : Cochain (F := F) U p 0)
    (hc : coboundary U p 0 c=0) : ContDiffOn ℝ ∞ (gluedFunction U p c) (ambient U) := by
  intro x hx
  let i := selectedIndex U x hx
  have hi : x ∈ U i := selectedIndex_mem U x hx
  have ht : x ∈ intersection U (fun _ : Fin 1 ↦ i) := fun _ ↦ hi
  have hs := (smooth (intersection U (fun _ : Fin 1 ↦ i)) (c (fun _ ↦ i))).contDiffAt
    ((intersection U (fun _ : Fin 1 ↦ i)).isOpen.mem_nhds ht)
  apply (hs.congr_of_eventuallyEq ?_).contDiffWithinAt
  filter_upwards [(U i).isOpen.mem_nhds hi] with y hy
  exact gluedFunction_eq U p c hc i hy

def gluedForm (p : ℕ) (c : Cochain (F := F) U p 0) (hc : coboundary U p 0 c=0) :
    Space (F := F) (ambient U) p :=
  pack (ambient U) (gluedFunction U p c) (gluedFunction_smooth U p c hc)

theorem augmentation_gluedForm (p : ℕ) (c : Cochain (F := F) U p 0)
    (hc : coboundary U p 0 c=0) : augmentation U p (gluedForm U p c hc)=c := by
  funext t
  apply ext_of_eqOn (intersection U t)
  intro x hx
  rw [augmentation_apply U p _ t hx]
  rw [gluedForm,pack_apply_mem _ _ _ (intersection_le_ambient U t hx),
    gluedFunction_eq U p c hc (t 0) (hx 0)]
  have ht : (fun _ : Fin 1 ↦ t 0)=t := by ext k; fin_cases k; rfl
  rw [ht]

theorem augmentation_range (p : ℕ) :
    (augmentation (F := F) U p).range=(coboundary U p 0).ker := by
  ext c
  constructor
  · rintro ⟨a,rfl⟩
    exact augmentation_closed U p a
  · intro hc
    exact ⟨gluedForm U p c hc,augmentation_gluedForm U p c hc⟩

theorem augmentation_d (p : ℕ) (a : Space (F := F) (ambient U) p) :
    differential U p 0 (augmentation U p a)=augmentation U (p+1) (d (ambient U) a) := by
  funext t
  exact restriction_d (intersection U t) (ambient U) (intersection_le_ambient U t) a

def augmentationEquiv (p : ℕ) : Space (F := F) (ambient U) p ≃ₗ[ℂ] (coboundary (F := F) U p 0).ker :=
  LinearEquiv.ofBijective ((augmentation U p).codRestrict _ (augmentation_closed U p)) ⟨
    fun _ _ h ↦ augmentation_injective U p (congrArg Subtype.val h),by
      intro c
      exact ⟨gluedForm U p c.val c.property,Subtype.ext (augmentation_gluedForm U p c.val c.property)⟩⟩

end ANNS.CechDeRham
