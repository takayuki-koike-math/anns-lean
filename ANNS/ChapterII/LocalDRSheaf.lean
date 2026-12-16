module

public import ANNS.ChapterI.LinearOpenPresheafEquiv
public import ANNS.ChapterII.PresheafGluing

/-! # ANNS II.3.65. The sheaf criterion for the native linear presheaves. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.LocalDeRham

open NativeCechForms

variable {X : TopCat.{0}} {ι : Type} {U V W : Opens X}
    (P : LinearOpenPresheaf.{0,0} X)

def underlying : X.Presheaf AddCommGrpCat.{0} where
  obj W := AddCommGrpCat.of (P.obj W.unop)
  map f := AddCommGrpCat.ofHom (P.restriction _ _ f.unop.le).toAddMonoidHom
  map_id _ := ConcreteCategory.hom_ext _ _ (P.restriction_refl _)
  map_comp _ _ := ConcreteCategory.hom_ext _ _ (fun x ↦
    (P.restriction_comp _ _ _ _ _ x).symm)

abbrev Glues : Prop := (underlying P).IsSheaf

def family (D : ι → Opens X) (s : ∀ i, P.obj (D i)) : P.Cochain D 0 :=
  fun t ↦ P.restriction (intersection D t) _ (fun _ h ↦ h 0) (s (t 0))

theorem family_closed (D : ι → Opens X) (s : ∀ i, P.obj (D i))
    (hs : (underlying P).IsCompatible D s) :
    P.coboundary D 0 (family P D s) = 0 := by
  funext t
  have e : P.restriction (D (t 0) ⊓ D (t 1)) _ inf_le_left (s (t 0)) =
      P.restriction (D (t 0) ⊓ D (t 1)) _ inf_le_right (s (t 1)) :=
    hs _ _
  have i : intersection D t ≤ D (t 0) ⊓ D (t 1) := fun _ h ↦ ⟨h 0,h 1⟩
  have he := congrArg (P.restriction _ _ i) e
  rw [P.restriction_comp,P.restriction_comp] at he
  rw [P.coboundary_apply,Fin.sum_univ_two]
  simp only [family,Fin.val_zero,pow_zero,one_smul,Fin.val_one,pow_one,neg_one_smul,
    P.restriction_comp,Pi.zero_apply]
  rw [← sub_eq_add_neg]
  exact sub_eq_zero.mpr he.symm

theorem augmentation_iff (D : ι → Opens X) (s : ∀ i, P.obj (D i))
    (a : P.obj (ambient D)) :
    P.augmentation D a = family P D s ↔ (underlying P).IsGluing D s a := by
  constructor
  · intro h i
    have hle : D i ≤ intersection D (fun _ : Fin 1 ↦ i) := fun _ h _ ↦ h
    have e := congrArg (P.restriction _ _ hle) (congrFun h (fun _ ↦ i))
    simp only [LinearOpenPresheaf.augmentation,LinearMap.coe_mk,AddHom.coe_mk,family,
      P.restriction_comp,P.restriction_refl] at e
    exact e
  · intro h
    funext t
    have e : P.restriction (D (t 0)) _ (le_iSup D (t 0)) a = s (t 0) := h (t 0)
    exact (P.restriction_comp _ _ _ (show intersection D t ≤ D (t 0) from fun _ h ↦ h 0)
      (le_iSup D (t 0)) a).symm.trans (congrArg _ e)

theorem glues_of_augmentation
    (h : ∀ {κ : Type} (D : κ → Opens X), P.AugmentationExact D) : Glues P := by
  apply (definition_3_50_gluing _).mpr
  intro κ D s hs
  have hmem : family P D s ∈ (P.coboundary D 0).ker := family_closed P D s hs
  rw [← (h D).2] at hmem
  obtain ⟨a,ha⟩ := hmem
  exact ⟨a,(augmentation_iff P D s a).mp ha,fun b hb ↦
    (h D).1 (((augmentation_iff P D s b).mpr hb).trans ha.symm)⟩

variable {P}

theorem Glues.ext (h : Glues P) {s t : P.obj U}
    (e : ∀ x : U, ∃ (W : Opens X) (_ : x.val ∈ W) (i : W ≤ U),
      P.restriction W U i s = P.restriction W U i t) : s = t := by
  choose W hx i eq using e
  exact TopCat.Sheaf.eq_of_locally_eq' (⟨underlying P,h⟩ : X.Sheaf AddCommGrpCat.{0})
    W U (fun x ↦ homOfLE (i x)) (fun y hy ↦ Opens.mem_iSup.mpr ⟨⟨y,hy⟩,hx ⟨y,hy⟩⟩)
      s t eq

theorem Glues.glue (h : Glues P) (D : ι → Opens X) (i : ∀ a, D a ≤ U)
    (hc : U ≤ iSup D) (s : ∀ a, P.obj (D a)) (hs : ∀ a b,
      P.restriction (D a ⊓ D b) _ inf_le_left (s a) =
        P.restriction (D a ⊓ D b) _ inf_le_right (s b)) :
    ∃ t : P.obj U, ∀ a, P.restriction _ _ (i a) t = s a := by
  let F : X.Sheaf AddCommGrpCat.{0} := ⟨underlying P,h⟩
  have hsf : (underlying P).IsCompatible D s := by intro a b; exact hs a b
  obtain ⟨t,ht,_⟩ := TopCat.Sheaf.existsUnique_gluing' F D U (fun a ↦ homOfLE (i a)) hc s hsf
  exact ⟨t,ht⟩

end ANNS.ChapterII.LocalDeRham
