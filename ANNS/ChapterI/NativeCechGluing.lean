module

public import ANNS.ChapterI.NativeCechForms

/-! # I.8.54: the native Cech horizontal edge is the global form space

For arbitrary covers of a general manifold, actual local bundle forms
glue uniquely. Smoothness is checked in the actual coefficient charts.
No finite-cover, partition, or sheaf gluing hypothesis is required.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
open CategoryTheory Set Function Filter Topology Bundle TopologicalSpace
open scoped ContDiff Manifold Simplicial BigOperators Classical

namespace ANNS.NativeCechForms
open BundleConnection.Primal

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {r : ℕ} {B : M → Type*} [∀ x,NormedAddCommGroup (B x)]
    [∀ x,NormedSpace ℝ (B x)] [∀ x,NormedSpace ℂ (B x)] [∀ x,IsScalarTower ℝ ℂ (B x)]
    [TopologicalSpace (TotalSpace (Fin r → ℂ) B)] [FiberBundle (Fin r → ℂ) B]
    [VectorBundle ℂ (Fin r → ℂ) B]
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin r → ℂ) B)
    {ι : Type*} (U : ι → Opens M)

def augmentation (p : ℕ) : Open.Space A (ambient U) p →ₗ[ℂ] Cochain A U p 0 where
  toFun a t := Open.restriction A (intersection U t) (ambient U) (intersection_le_ambient U t) a
  map_add' a b := by funext t; exact map_add _ _ _
  map_smul' z a := by
    funext t
    change Open.restriction A _ _ _ (z • a)=z • Open.restriction A _ _ _ a
    exact map_smul _ _ _

theorem augmentation_apply (p : ℕ) (a : Open.Space A (ambient U) p)
    (t : Fin 1 → ι) {x : M} (hx : x ∈ intersection U t) :
    (augmentation A U p a t).val x=a.val x :=
  Open.restriction_apply A (intersection U t) (ambient U) (intersection_le_ambient U t) a hx

theorem augmentation_closed (p : ℕ) (a : Open.Space A (ambient U) p) :
    coboundary A U p 0 (augmentation A U p a)=0 := by
  funext t
  apply Open.ext A
  intro x hx
  rw [coboundary_apply_at A U p 0 _ t hx,Fin.sum_univ_two]
  rw [augmentation_apply A U p a _ (intersection_le U _ t hx),
    augmentation_apply A U p a _ (intersection_le U _ t hx)]
  simp

theorem augmentation_injective (p : ℕ) : Injective (augmentation A U p) := by
  intro a b he
  apply Open.ext A
  intro x hx
  obtain ⟨i,hi⟩ := TopologicalSpace.Opens.mem_iSup.mp hx
  have hxt : x ∈ intersection U (fun _ : Fin 1 ↦ i) := fun _ ↦ hi
  have h := congrArg (fun c : Cochain A U p 0 ↦ (c (fun _ ↦ i)).val x) he
  simpa only [augmentation_apply A U p _ _ hxt] using h

theorem zero_cocycle_agree (p : ℕ) (c : Cochain A U p 0)
    (hc : coboundary A U p 0 c=0) (i j : ι) {x : M} (hi : x ∈ U i) (hj : x ∈ U j) :
    (c (fun _ ↦ i)).val x=(c (fun _ ↦ j)).val x := by
  let t : Fin 2 → ι := ![i,j]
  have hx : x ∈ intersection U t := by intro k; fin_cases k <;> assumption
  have h0 : t ∘ (0 : Fin 2).succAbove=(fun _ : Fin 1 ↦ j) := by ext k; fin_cases k; rfl
  have h1 : t ∘ (1 : Fin 2).succAbove=(fun _ : Fin 1 ↦ i) := by ext k; fin_cases k; rfl
  have h := congrArg (fun a : Cochain A U p 1 ↦ (a t).val x) hc
  rw [coboundary_apply_at A U p 0 c t hx,Fin.sum_univ_two] at h
  rw [congrArg (fun s : Fin 1 → ι ↦ (c s).val x) h0,
    congrArg (fun s : Fin 1 → ι ↦ (c s).val x) h1] at h
  simp only [Fin.val_zero,pow_zero,one_smul,Fin.val_one,pow_one,neg_one_smul] at h
  exact (sub_eq_zero.mp (by simpa only [sub_eq_add_neg,Pi.zero_apply,Submodule.coe_zero] using h)).symm

def selectedIndex (x : M) (hx : x ∈ ambient U) : ι :=
  (TopologicalSpace.Opens.mem_iSup.mp hx).choose

theorem selectedIndex_mem (x : M) (hx : x ∈ ambient U) : x ∈ U (selectedIndex U x hx) :=
  (TopologicalSpace.Opens.mem_iSup.mp hx).choose_spec

def gluedSection (p : ℕ) (c : Cochain A U p 0) : Section (E := E) (B := B) p := fun x ↦
  if hx : x ∈ ambient U then (c (fun _ ↦ selectedIndex U x hx)).val x else 0

theorem gluedSection_eq (p : ℕ) (c : Cochain A U p 0)
    (hc : coboundary A U p 0 c=0) (i : ι) {x : M} (hx : x ∈ U i) :
    gluedSection A U p c x=(c (fun _ ↦ i)).val x := by
  have hxW : x ∈ ambient U := (le_iSup U i) hx
  rw [gluedSection,dite_eq_left hxW]
  exact zero_cocycle_agree A U p c hc _ i (selectedIndex_mem U x hxW) hx

theorem gluedSection_smooth (p : ℕ) (c : Cochain A U p 0)
    (hc : coboundary A U p 0 c=0) : Open.SmoothOn A (ambient U) (gluedSection A U p c) := by
  intro j y hy
  let i := selectedIndex U ((A.chart j).symm y) hy.2
  have hi : (A.chart j).symm y ∈ U i := selectedIndex_mem U _ hy.2
  have ht : y ∈ Open.domain A (intersection U (fun _ : Fin 1 ↦ i)) j := ⟨hy.1,fun _ ↦ hi⟩
  have hs := ((c (fun _ : Fin 1 ↦ i)).property.1 j).contDiffAt
    ((Open.domain A (intersection U (fun _ : Fin 1 ↦ i)) j).isOpen.mem_nhds ht)
  apply (hs.congr_of_eventuallyEq ?_).contDiffWithinAt
  filter_upwards [(Open.domain A (intersection U (fun _ : Fin 1 ↦ i)) j).isOpen.mem_nhds ht] with z hz
  exact Open.coordinate_congr_at A _ _ j z (gluedSection_eq A U p c hc i (hz.2 0))

def gluedForm (p : ℕ) (c : Cochain A U p 0) (hc : coboundary A U p 0 c=0) :
    Open.Space A (ambient U) p :=
  Open.pack A (ambient U) (gluedSection A U p c) (gluedSection_smooth A U p c hc)

theorem augmentation_gluedForm (p : ℕ) (c : Cochain A U p 0)
    (hc : coboundary A U p 0 c=0) : augmentation A U p (gluedForm A U p c hc)=c := by
  funext t
  apply Open.ext A
  intro x hx
  rw [augmentation_apply A U p _ t hx]
  rw [gluedForm,Open.pack_apply A (ambient U) _ _ (intersection_le_ambient U t hx),
    gluedSection_eq A U p c hc (t 0) (hx 0)]
  have ht : (fun _ : Fin 1 ↦ t 0)=t := by ext k; fin_cases k; rfl
  rw [ht]

theorem augmentation_range (p : ℕ) :
    (augmentation A U p).range=(coboundary A U p 0).ker := by
  ext c
  constructor
  · rintro ⟨a,rfl⟩
    exact augmentation_closed A U p a
  · intro hc
    exact ⟨gluedForm A U p c hc,augmentation_gluedForm A U p c hc⟩

def augmentationEquiv (p : ℕ) : Open.Space A (ambient U) p ≃ₗ[ℂ] (coboundary A U p 0).ker :=
  LinearEquiv.ofBijective ((augmentation A U p).codRestrict _ (augmentation_closed A U p)) ⟨
    fun _ _ h ↦ augmentation_injective A U p (congrArg Subtype.val h),by
      intro c
      exact ⟨gluedForm A U p c.val c.property,Subtype.ext (augmentation_gluedForm A U p c.val c.property)⟩⟩

end ANNS.NativeCechForms
