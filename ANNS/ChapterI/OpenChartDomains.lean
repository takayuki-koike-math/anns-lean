module

public import ANNS.ChapterI.NativeCechForms

/-! # Open sets transported through an actual partial homeomorphism

These are the genuine source/target intersections, including empty opens.
Transport preserves arbitrary unions and nonempty finite intersections.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
open Set Function TopologicalSpace

namespace ANNS.OpenChartDomains
open NativeCechForms

variable {M E : Type*} [TopologicalSpace M] [TopologicalSpace E]
    (χ : OpenPartialHomeomorph M E)

def image (W : Opens M) : Opens E :=
  ⟨χ.target ∩ χ.symm ⁻¹' W,χ.isOpen_inter_preimage_symm W.isOpen⟩

def preimage (V : Opens E) : Opens M :=
  ⟨χ.source ∩ χ ⁻¹' V,χ.isOpen_inter_preimage V.isOpen⟩

theorem preimage_source (V : Opens E) : (preimage χ V : Set M) ⊆ χ.source := fun _ hx ↦ hx.1

theorem image_target (W : Opens M) : (image χ W : Set E) ⊆ χ.target := fun _ hx ↦ hx.1

theorem preimage_image (W : Opens M) (hW : (W : Set M) ⊆ χ.source) :
    preimage χ (image χ W)=W := by
  ext x
  constructor
  · intro hx
    simpa only [Set.mem_preimage,χ.left_inv hx.1] using hx.2.2
  · intro hx
    exact ⟨hW hx,χ.map_source (hW hx),by simpa only [Set.mem_preimage,χ.left_inv (hW hx)] using hx⟩

theorem image_preimage (V : Opens E) (hV : (V : Set E) ⊆ χ.target) :
    image χ (preimage χ V)=V := by
  ext y
  constructor
  · intro hy
    simpa only [Set.mem_preimage,χ.right_inv hy.1] using hy.2.2
  · intro hy
    exact ⟨hV hy,χ.map_target (hV hy),by simpa only [Set.mem_preimage,χ.right_inv (hV hy)] using hy⟩

theorem preimage_bot : preimage χ ⊥=⊥ := by
  ext x
  change (x ∈ χ.source ∧ False) ↔ False
  simp

theorem preimage_le_of_le_image (W : Opens M) (V : Opens E) (h : V ≤ image χ W) :
    preimage χ V≤W := by
  intro x hx
  change x ∈ (W : Set M)
  have hh : χ.symm (χ x) ∈ (W : Set M) := (h hx.2).2
  rw [χ.left_inv hx.1] at hh
  exact hh

theorem preimage_intersection {ι : Type*} (V : ι → Opens E) (m : ℕ) (t : Fin (m+1) → ι) :
    intersection (fun i ↦ preimage χ (V i)) t=preimage χ (intersection V t) := by
  ext x
  constructor
  · intro hx
    exact ⟨(hx 0).1,fun i ↦ (hx i).2⟩
  · intro hx i
    exact ⟨hx.1,hx.2 i⟩

theorem preimage_ambient {ι : Type*} (V : ι → Opens E) :
    ambient (fun i ↦ preimage χ (V i))=preimage χ (ambient V) := by
  ext x
  constructor
  · intro hx
    obtain ⟨i,hi⟩ := Opens.mem_iSup.mp hx
    exact ⟨hi.1,Opens.mem_iSup.mpr ⟨i,hi.2⟩⟩
  · rintro ⟨hx,hy⟩
    obtain ⟨i,hi⟩ := Opens.mem_iSup.mp hy
    exact Opens.mem_iSup.mpr ⟨i,hx,hi⟩

end ANNS.OpenChartDomains
