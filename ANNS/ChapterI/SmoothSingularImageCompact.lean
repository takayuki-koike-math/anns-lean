module

public import ANNS.ChapterI.SmoothSingularInSubset

/-! # The compact actual image of a smooth simplex and its faces -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
open Set TopologicalSpace

namespace ANNS.SmoothSingular

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] {p : ℕ}

def imageCompact (σ : Simplex E M p) : Compacts M :=
  ⟨(extension σ).map '' SimplexCurrents.simplex p,ManifoldSimplexCurrents.image_compact (extension σ)⟩

theorem mem_imageCompact (σ : Simplex E M p) (x : SimplexCurrents.simplex p) : σ.val x ∈ imageCompact σ := by
  rw [← extension_apply σ x]
  exact mem_image_of_mem (extension σ).map x.property

theorem imageCompact_subset (σ : Simplex E M p) (W : Set M) (hσ : ∀ x,σ.val x ∈ W) :
    (imageCompact σ : Set M) ⊆ W := by
  rintro _ ⟨x,hx,rfl⟩
  rw [show (extension σ).map x=σ.val ⟨x,hx⟩ from extension_apply σ ⟨x,hx⟩]
  exact hσ ⟨x,hx⟩

theorem face_mem_imageCompact (σ : Simplex E M (p+1)) (i : Fin (p+2)) (x : SimplexCurrents.simplex p) :
    (face σ i).val x ∈ imageCompact σ :=
  mem_imageCompact σ ⟨SimplexCurrents.face p i x.val,SimplexCurrents.face_mem p i x.property⟩

end ANNS.SmoothSingular
