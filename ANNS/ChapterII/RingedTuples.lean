module

public import ANNS.ChapterII.RingedCoordinates

/-! # II.3.104. The sheaf of compatible tuples -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 200000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry

namespace ANNS.ChapterII.Ringed


namespace Descent
open OrderedCech OrderedCech.Comparison
attribute [local instance] has_ext
universe u
variable {X : RingedSpace.{u}}

open Modules
variable {M : Modules.Mod X} {U V W T D : Opens X}
variable {N : Modules.Mod X} {ι : Type u} {P : ι → Opens X}

open Descent.Frame

namespace Atlas
variable (A : Atlas X)

def groups : X.carrier.Presheaf AddCommGrpCat.{u} where
  obj T := AddCommGrpCat.of (A.tuples T.unop)
  map f := AddCommGrpCat.ofHom (A.restrict f.unop.le)
  map_id _ := AddCommGrpCat.ext (fun x ↦ Subtype.ext (funext fun i ↦ idR (x.val i)))
  map_comp f g := AddCommGrpCat.ext (fun x ↦ Subtype.ext (funext fun i ↦
    (compR (inf_le_inf g.unop.le (le_refl (A.U i)))
      (inf_le_inf f.unop.le (le_refl (A.U i))) (x.val i)).symm))

theorem meet_cover {T : Opens X} (h : T ≤ iSup P) : T ≤ ⨆ i, T ⊓ P i := by
  rw [← inf_iSup_eq]
  exact le_inf le_rfl h

theorem coord_glue (x : ∀ j, A.tuples (P j))
    (hx : TopCat.Presheaf.IsCompatible A.groups P x) (i : A.I) :
    ∃ z : R X (iSup P ⊓ A.U i), ∀ j,
      resR (inf_le_inf (le_iSup P j) (le_refl (A.U i))) z = (x j).val i := by
  let V (j : ι) := P j ⊓ A.U i
  have hv : iSup P ⊓ A.U i ≤ iSup V := by
    unfold V
    rw [← iSup_inf_eq]
  refine (X.sheaf.existsUnique_gluing' V _ (fun j ↦
    homOfLE (inf_le_inf (le_iSup P j) (le_refl (A.U i)))) hv
      (fun j ↦ (x j).val i) ?_).exists
  intro j k
  have h := congrArg (fun z : A.tuples (P j ⊓ P k) ↦ z.val i) (hx j k)
  have hh : V j ⊓ V k ≤ (P j ⊓ P k) ⊓ A.U i :=
    le_inf (le_inf (inf_le_left.trans inf_le_left) (inf_le_right.trans inf_le_left))
      (inf_le_left.trans inf_le_right)
  have e := congrArg (resR hh) h
  change resR hh (resR _ ((x j).val i)) = resR hh (resR _ ((x k).val i)) at e
  rw [compR,compR] at e
  exact e

theorem sheaf : A.groups.IsSheaf := by
  apply (TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing _).mpr
  intro ι P x hx
  change ∀ j, A.tuples (P j) at x
  choose z hz using A.coord_glue x hx
  have hz' (i : A.I) (j : ι) (D : Opens X) (h : D ≤ P j) (k : D ≤ A.U i) :
      resR (le_inf (h.trans (le_iSup P j)) k) (z i) = resR (le_inf h k) ((x j).val i) := by
    have e := congrArg (resR (le_inf h k)) (hz i j)
    rw [compR] at e
    exact e
  have hg : z ∈ A.tuples (iSup P) := by
    intro i j D h hi hj
    apply X.sheaf.eq_of_locally_eq' (fun k ↦ D ⊓ P k) D (fun _ ↦ homOfLE inf_le_left) (meet_cover h)
    intro k
    change resR (inf_le_left : D ⊓ P k ≤ D) (resR _ (z i)) = resR _ (_ * resR _ (z j))
    rw [compR,map_mul,compR,g_res,hz' i k _ inf_le_right (inf_le_left.trans hi),
      hz' j k _ inf_le_right (inf_le_left.trans hj)]
    exact (x k).property i j _ inf_le_right (inf_le_left.trans hi) (inf_le_left.trans hj)
  refine ⟨⟨z,hg⟩,fun j ↦ Subtype.ext (funext fun i ↦ hz i j),?_⟩
  intro y hy
  change A.tuples (iSup P) at y
  apply Subtype.ext
  funext i
  have he : iSup P ⊓ A.U i ≤ ⨆ j, P j ⊓ A.U i := by rw [← iSup_inf_eq]
  apply X.sheaf.eq_of_locally_eq' _ _ (fun j ↦ homOfLE (inf_le_inf (le_iSup P j) (le_refl _))) he
  intro j
  exact (congrArg (fun a : A.tuples (P j) ↦ a.val i) (hy j)).trans (hz i j).symm

def moduleSheaf : Modules.Mod X := by
  letI (T : (Opens X)ᵒᵖ) : Module ((ring X).obj.obj T) (A.groups.obj T) :=
    inferInstanceAs (Module (R X T.unop) (A.tuples T.unop))
  exact ⟨PresheafOfModules.ofPresheaf A.groups (fun {_ _} f ↦ A.restrict_smul f.unop.le), A.sheaf⟩

end Atlas
end Descent
end ANNS.ChapterII.Ringed
