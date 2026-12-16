module

public import ANNS.ChapterII.InternalHomSections
public import ANNS.ChapterII.RingedProduct

/-! # ANNS II.3.103, II.3.108. The internal Hom is a sheaf of modules. Glue maps on all subopens. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry

namespace ANNS.ChapterII.Ringed.InternalHom

open Modules Descent Descent.Frame
universe u
variable {X : RingedSpace.{u}} {U V W T D : Opens X}
    {M N P Q : Modules.Mod X}

variable {ι : Type u} {B : ι → Opens X}

def glueData (z : ∀ i, sections M N (B i)) (hz : (groups M N).IsCompatible B z) :
    LocalMap M N B where
  map i _ h := atOpen (z i) h
  natural i _ _ h k s := natural (z i) h k s
  agree i j _ h k s :=
    congrArg (fun a : sections M N (B i ⊓ B j) ↦ atOpen a (le_inf h k) s) (hz i j)

theorem separated (h : T ≤ iSup B) (a b : sec M T)
    (e : ∀ i, resM (inf_le_left : T ⊓ B i ≤ T) a = resM inf_le_left b) : a = b :=
  TopCat.Sheaf.eq_of_locally_eq' ((SheafOfModules.toSheaf.{u} (ring X)).obj M)
    (fun i ↦ T ⊓ B i) T (fun _ ↦ homOfLE inf_le_left) (Atlas.meet_cover h) a b e

variable (f : LocalMap M N B)

theorem patch_exists (h : T ≤ iSup B) (s : sec M T) :
    ∃ t : sec N T, ∀ i, resM (inf_le_left : T ⊓ B i ≤ T) t = f.patch s i :=
  (TopCat.Sheaf.existsUnique_gluing' ((SheafOfModules.toSheaf.{u} (ring X)).obj N)
    (fun i ↦ T ⊓ B i) T (fun _ ↦ homOfLE inf_le_left)
    (Atlas.meet_cover h) _ (f.compatible s)).exists

def paste (h : T ≤ iSup B) (s : sec M T) : sec N T :=
  (patch_exists f h s).choose

theorem paste_res (h : T ≤ iSup B) (s : sec M T) (i : ι) (k : D ≤ T) (l : D ≤ B i) :
    resM k (paste f h s) = f.map i l (resM k s) := by
  have e := congrArg (resM (le_inf k l)) ((patch_exists f h s).choose_spec i)
  unfold LocalMap.patch at e
  rw [res_comp,f.natural,res_comp] at e
  exact e

def pasteLinear (h : T ≤ iSup B) : sec M T →ₗ[R X T] sec N T where
  toFun := paste f h
  map_add' a b := by
    apply separated h
    intro i
    rw [res_add,paste_res f h _ i _ inf_le_right,paste_res f h _ i _ inf_le_right,
      paste_res f h _ i _ inf_le_right,res_add,map_add]
  map_smul' r a := by
    apply separated h
    intro i
    change _ = resM _ (r • _)
    rw [res_smul,paste_res f h _ i _ inf_le_right,paste_res f h _ i _ inf_le_right,res_smul,map_smul]

def amalgamate : sections M N (iSup B) := by
  refine ⟨fun j ↦ pasteLinear f j.property,?_⟩
  intro T D h k a
  change resM k (paste f h a) = paste f (k.trans h) (resM k a)
  apply separated (k.trans h)
  intro i
  rw [res_comp,paste_res f _ _ i _ inf_le_right,paste_res f _ _ i _ inf_le_right,res_comp]

theorem sheaf (M N : Modules.Mod X) : (groups M N).IsSheaf := by
  apply (TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing _).mpr
  intro ι B z hz
  change ∀ i, sections M N (B i) at z
  let g := glueData z hz
  refine ⟨amalgamate g,?_,?_⟩
  · intro i
    apply ext
    intro T h a
    have e := paste_res g (h.trans (le_iSup B i)) a i (le_refl T) h
    rw [Framing.resM_id,Framing.resM_id] at e
    exact e
  · intro y hy
    change sections M N (iSup B) at y
    apply ext
    intro T h a
    apply separated h
    intro i
    change resM _ (atOpen y h a) = resM _ (paste g h a)
    rw [natural,paste_res g h a i _ inf_le_right]
    exact congrArg (fun t : sections M N (B i) ↦ atOpen t
      (inf_le_right : T ⊓ B i ≤ B i) (resM inf_le_left a)) (hy i)

def homSheaf (M N : Modules.Mod X) : Modules.Mod X := by
  letI (T : (Opens X)ᵒᵖ) : Module ((ring X).obj.obj T) ((groups M N).obj T) :=
    inferInstanceAs (Module (R X T.unop) (sections M N T.unop))
  exact ⟨PresheafOfModules.ofPresheaf (groups M N) (fun {_ _} f ↦ restrict_smul f.unop.le),
    sheaf M N⟩

end ANNS.ChapterII.Ringed.InternalHom
