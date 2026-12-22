module

public import ANNS.ChapterIII.KazamaMVSquare

/-! # ANNS III.2.199. Mayer–Vietoris is natural when both members of the cover shrink -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 820000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Kazama.Suspension

set_option backward.defeqAttrib.useBackward true
open ANNS.ChapterII ANNS.ChapterII.OrderedCech
open ANNS.ChapterII.OrderedCech.Comparison ANNS.ChapterII.OrderedCech.Comparison.Along
open ANNS.ChapterIII.Bumping CategoryTheory.Abelian
attribute [local instance] has_ext

variable {Y : TopCat.{0}} {B D G H : Opens Y}
variable (i : B ≤ G) (j : D ≤ H)

theorem ext_square {S T : ShortComplex (AbSheaf Y)} (b : S.ShortExact) (e : T.ShortExact)
    (f : S ⟶ T) {F : AbSheaf Y} (x : Ext.{0} T.X₁ F 0) :
    (Ext.mk₀ f.τ₃).comp (e.extClass.comp x (add_zero 1)) (zero_add 1) =
      b.extClass.comp ((Ext.mk₀ f.τ₁).comp x (zero_add 0)) (add_zero 1) := by
  rw [← Ext.comp_assoc_of_third_deg_zero,← b.extClass_naturality e f,
    Ext.comp_assoc_of_third_deg_zero]

theorem restrict_delta (F : AbSheaf Y) (x : ambient F (G ⊓ H) 0) :
    Along.restriction (sup_le_sup i j)
        ((Opens.mayerVietorisSquare G H).δ F 0 1 rfl x) =
      (Opens.mayerVietorisSquare B D).δ F 0 1 rfl
        (Along.restriction (inf_le_inf i j) x) :=
  ext_square (Opens.mayerVietorisSquare B D).shortComplex_shortExact
    (Opens.mayerVietorisSquare G H).shortComplex_shortExact (squareMap i j) x

theorem restrict_obstruction (F : AbSheaf Y) (s : S F.obj (G ⊓ H)) :
    Along.restriction (sup_le_sup i j) (obstruction F G H s) =
      obstruction F B D (OrderedCech.res F.obj (inf_le_inf i j) s) := by
  let x := (zeroth F (G ⊓ H)).symm s
  have e : (zeroth F (B ⊓ D)).symm (OrderedCech.res F.obj (inf_le_inf i j) s) =
      Along.restriction (inf_le_inf i j) x := by
    apply (zeroth F (B ⊓ D)).injective
    rw [AddEquiv.apply_symm_apply,zeroth_res,show zeroth F _ x = s from
      (zeroth F _).apply_symm_apply _]
  exact (restrict_delta i j F x).trans
    (congrArg (fun y : ambient F (B ⊓ D) 0 =>
      (Opens.mayerVietorisSquare B D).δ F 0 1 rfl y) e.symm)

end ANNS.ChapterIII.Kazama.Suspension
