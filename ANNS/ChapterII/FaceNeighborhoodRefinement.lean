module

public import ANNS.ChapterII.FaceNeighborhoodFinite

/-! # ANNS II.3.118. Simultaneous finite covers for all coefficients. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.FaceNeighborhood

open SimplicialStars Set Topology Filter
open OrderedCech OrderedCech.Comparison OrderedCech.TopologicalComparison
open scoped Classical
universe u v
variable {X : TopCat.{u}} {ι : Type v} {Z : Set X} {κ : Type u}
    (T : Triangulation X ι)


/-- A geometric stage independent of the coefficient sheaf. -/
structure GoodFamily {X : TopCat.{u}} (Z : Set X) where
  J : Type u
  finite : Finite J
  U : J → Opens X
  covers : Z ⊆ (iSup U : Opens X)
  good : Good U
  compact : ∀ j, IsCompact (closure (U j : Set X))

variable (hZ : IsCompact Z)
include T hZ in
theorem refine_good (B : κ → Opens X) (h : Z ⊆ (iSup B : Opens X))
    (W : Z → Opens X) (hw : ∀ z : Z, z.val ∈ W z) :
    ∃ P : GoodFamily Z, ∃ r : Refinement B P.U, ∀ j,
      closure (P.U j : Set X) ⊆ (B (r.index j) : Set X) ∧
      ∃ z : Z, closure (P.U j : Set X) ⊆ (W z : Set X) := by
  choose i hi using (fun z : Z ↦ Opens.mem_iSup.mp (h z.property))
  choose m hm hs using (fun z : Z ↦ patch_between T z.val (B (i z) ⊓ W z) ⟨hi z,hw z⟩)
  obtain ⟨S,hS⟩ := hZ.elim_finite_subcover
    (fun z : Z ↦ (patch T z.val (m z) : Set X)) (fun _ ↦ (patch T _ _).isOpen)
    (fun x hx ↦ mem_iUnion.mpr ⟨⟨x,hx⟩,Barycentric.mem_cell _ _⟩)
  let U : S → Opens X := fun z ↦ patch T z.val.val (m z.val)
  have hu : Z ⊆ (iSup U : Opens X) := by
    intro x hx
    obtain ⟨z,hz,hx'⟩ := mem_iUnion₂.mp (hS hx)
    exact Opens.mem_iSup.mpr ⟨⟨z,hz⟩,hx'⟩
  let P : GoodFamily Z := ⟨S,inferInstance,U,hu,
    good_patches T (fun z : S ↦ z.val.val) (fun z ↦ m z.val),fun z ↦ hm z.val⟩
  let r : Refinement B P.U :=
    ⟨fun z ↦ i z.val,fun z _ hx ↦ (hs z.val (subset_closure hx)).1⟩
  exact ⟨P,r,fun z ↦ ⟨fun _ hx ↦ (hs z.val hx).1,z.val,fun _ hx ↦ (hs z.val hx).2⟩⟩

include T hZ in
theorem good_start : Nonempty (GoodFamily Z) := by
  obtain ⟨P,_⟩ := refine_good T hZ (fun _ : PUnit.{u+1} ↦ (⊤ : Opens X))
    (fun _ _ ↦ Opens.mem_iSup.mpr ⟨PUnit.unit,trivial⟩) (fun _ ↦ ⊤) (fun _ ↦ trivial)
  exact ⟨P⟩

end ANNS.ChapterII.FaceNeighborhood
