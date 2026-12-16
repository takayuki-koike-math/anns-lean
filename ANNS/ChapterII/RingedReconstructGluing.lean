module

public import ANNS.ChapterII.RingedReconstructTransitions

/-! # II.3.97. Separation by values and descent of sections -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 200000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry

namespace ANNS.ChapterII.Ringed


open scoped Manifold ContDiff
open Topology Filter

namespace LocRingSpC
open LocallyRingedSpace.IsOpenImmersion
variable {X Y : LocRingSpC}

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

namespace Reconstruction
variable (a : ∀ p : X.space, Patch X E p)

def cover (W : Opens X.space) (p : X.space) : Opens X.space :=
  imageOpen (a p).i ((Opens.map (a p).i.val.base).obj W)

theorem cover_le (W : Opens X.space) (p : X.space) : cover a W p ≤ W :=
  Set.image_preimage_subset _ _

theorem mem_cover (W : Opens X.space) (x : W) : x.val ∈ cover a W x.val := by
  let c := a x.val
  exact ⟨c.center,show c.i.val.base c.center ∈ W from c.atCenter.symm ▸ x.property,c.atCenter⟩

theorem cover_all (W : Opens X.space) : W ≤ iSup (cover a W) :=
  fun x hx ↦ Opens.mem_iSup.mpr ⟨x,mem_cover a W ⟨x,hx⟩⟩

include a in
theorem section_ext {W : Opens X.space} {s t : Sections X.space W}
    (h : ∀ x : W, X.value x s = X.value x t) : s = t := by
  apply X.space.sheaf.eq_of_locally_eq' (cover a W) W (fun p ↦ homOfLE (cover_le a W p))
    (cover_all a W)
  intro p
  let c := a p
  let T := (Opens.map c.i.val.base).obj W
  let P := Functions.smooth 𝓘(ℝ,E) (TopCat.of c.V)
  have he : c.i.val.c.app (op W) s = c.i.val.c.app (op W) t := by
    apply Subtype.ext
    funext x
    exact (P.value_point x _).symm.trans
      ((remark_3_95 c.i (V := W) x s).trans ((h _).trans
        ((remark_3_95 c.i (V := W) x t).symm.trans (P.value_point x _))))
  exact (ConcreteCategory.congr_hom (app_invApp c.i.val W) s).symm.trans
    ((congrArg (invApp c.i.val T) he).trans
      (ConcreteCategory.congr_hom (app_invApp c.i.val W) t))

theorem descend {W : Opens X.space} {g : X.space → ℂ}
    (h : ∀ p, Represents (X := X) (cover a W p) g) : Represents (X := X) W g := by
  choose s hs using h
  have ht : TopCat.Presheaf.IsCompatible X.space.presheaf (cover a W) s := by
    intro i j
    apply section_ext a
    intro x
    exact (value_res inf_le_left (s i) x).trans ((hs i _).trans
      ((hs j _).symm.trans (value_res inf_le_right (s j) x).symm))
  obtain ⟨t,ht',_⟩ := X.space.sheaf.existsUnique_gluing' (cover a W) W
    (fun p ↦ homOfLE (cover_le a W p)) (cover_all a W) s ht
  refine ⟨t,fun x ↦ ?_⟩
  let y : cover a W x.val := ⟨x.val,mem_cover a W x⟩
  exact (value_res (cover_le a W x.val) t y).symm.trans
    ((congrArg (X.value y) (ht' x.val)).trans (hs x.val y))

end Reconstruction

end LocRingSpC
end ANNS.ChapterII.Ringed
