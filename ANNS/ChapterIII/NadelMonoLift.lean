module

public import ANNS.ChapterIII.TensorSheafSwap
public import ANNS.ChapterII.RingedGlue
public import ANNS.ChapterII.SheafModuleCriteria

/-! # ANNS III.2.135. Gluing local lifts through a monomorphism -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed Filter Set
open scoped Topology Classical


namespace DefiningIdeal

open RankDescent Descent ANNS.ChapterII.Ringed.Descent.Frame
open Modules MonoidalCategory HolBundle
open scoped TensorProduct
set_option maxRecDepth 4096
set_option backward.defeqAttrib.useBackward true

variable {S : RingedSpace.{0}} {M N : Modules.Mod S} {U T : Opens S}


theorem map_res (f : M ⟶ N) (i : T ≤ U) (v : sec M U) :
    f.val.app (op T) (resM i v) = resM i (f.val.app (op U) v) :=
  PresheafOfModules.naturality_apply f.val (homOfLE i).op v

theorem lift_mono (f : M ⟶ N) (hm : Mono f) (v : sec N U)
    (hl : ∀ x ∈ U, ∃ (W : Opens S) (i : W ≤ U),x ∈ W ∧
      ∃ w : sec M W, f.val.app (op W) w = resM i v) :
    ∃ w : sec M U, f.val.app (op U) w = v := by
  choose W i h w e using fun x : U => hl x.val x.property
  have hc : U ≤ iSup W := fun x hx => Opens.mem_iSup.mpr ⟨⟨x,hx⟩,h _⟩
  have hi := (SheafModules.mono_iff_sections_injective _ f).mp hm
  have hw : TopCat.Presheaf.IsCompatible M.val.presheaf W w := by
    intro x y
    change resM inf_le_left (w x) = resM inf_le_right (w y)
    apply hi (W x ⊓ W y)
    rw [map_res,map_res,e,e,res_comp,res_comp]
  obtain ⟨a,ha⟩ := (TopCat.Sheaf.existsUnique_gluing' ((SheafOfModules.toSheaf.{0} (ring S)).obj M)
    W U (fun x => homOfLE (i x)) hc _ hw).exists
  refine ⟨a,TopCat.Sheaf.eq_of_locally_eq' ((SheafOfModules.toSheaf.{0} (ring S)).obj N)
    W U (fun x => homOfLE (i x)) hc _ _ ?_⟩
  intro x
  change resM (i x) _ = resM (i x) v
  rw [← map_res,show resM (i x) a = w x from ha x,e x]

end DefiningIdeal

end ANNS.ChapterIII.ComplexGeometry
