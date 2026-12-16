module

public import Oka.CechColumns
public import Oka.Thickening

/-! The presheaf used for extension by zero. Its sections over a set not contained in the open are zero. Sheafification will preserve monomorphisms. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Locality
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open AnalyticSheaf Transfer Stein SiteSections
open Stein.Open
variable {Y : Type} [TopologicalSpace Y]
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of Y)} {U V W T : Opens Y}
variable {F H : SheafOfModules.{0} R} {M N : SheafOfModules.{0} (ring U R)} {S P : Opens U}


theorem down_mono (U : Opens Y) (i : V ≤ W) : down U V ≤ down U W := fun _ hx => i hx

abbrev raw (M : SheafOfModules.{0} (ring U R)) (V : Opens Y) : ModuleCat (Coeff R V) :=
  (ModuleCat.restrictScalars (ρ R (Open.cut U V))).obj (M.val.obj (op (down U V)))

def extPart (M : SheafOfModules.{0} (ring U R)) (V : Opens Y) : Submodule (Coeff R V) (raw M V) where
  carrier := {x | ¬ V ≤ U → x = 0}
  zero_mem' _ := rfl
  add_mem' := fun hx hy h => by rw [hx h,hy h,add_zero]
  smul_mem' := fun a x hx h => by rw [hx h,smul_zero]

abbrev Ext (M : SheafOfModules.{0} (ring U R)) (V : Opens Y) := ModuleCat.of (Coeff R V) (extPart M V)

def restrictExt (M : SheafOfModules.{0} (ring U R)) (i : V ≤ W) :
    Ext M W ⟶ (ModuleCat.restrictScalars (ρ R i)).obj (Ext M V) :=
  ModuleCat.ofHom (X := Ext M W) (Y := (ModuleCat.restrictScalars (ρ R i)).obj (Ext M V)) {
    toFun := fun x => ⟨rst M (down_mono U i) x.val, fun h => by
      rw [x.property (fun e => h (i.trans e))]
      exact rst_zero M _⟩
    map_add' := fun x y => Subtype.ext (Thickening.rst_add M (down_mono U i) x.val y.val)
    map_smul' := by
      intro a x
      apply Subtype.ext
      let b : Coeff (ring U R) (down U W) := ρ R (Open.cut U W) a
      let c : Coeff (ring U R) (down U V) := ρ R (Open.cut U V) (ρ R i a)
      have h : ρ (ring U R) (down_mono U i) b = c := by
        exact (Transfer.rr (up_mono U (down_mono U i)) (Open.cut U W) a).trans (Transfer.rr (Open.cut U V) i a).symm
      exact (rst_smul M (down_mono U i) b x.val).trans (by rw [h]; rfl) }

def preExt (M : SheafOfModules.{0} (ring U R)) : PresheafOfModules.{0} R.obj where
  obj V := Ext M V.unop
  map i := restrictExt M i.unop.le
  map_id := by
    intro V
    ext x
    exact Subtype.ext (rst_id M x.val)
  map_comp := by
    intro V W T i j
    ext x
    exact Subtype.ext (rst_rst M (down_mono U j.unop.le) (down_mono U i.unop.le) x.val).symm

def extMap (a : M ⟶ N) : preExt M ⟶ preExt N where
  app V := ModuleCat.ofHom (X := Ext M V.unop) (Y := Ext N V.unop) {
    toFun x := ⟨action a _ x.val,fun h => by rw [x.property h]; exact map_zero (action a _)⟩
    map_add' x y := Subtype.ext (map_add (action a _) x.val y.val)
    map_smul' r x := Subtype.ext (map_smul (action a _) (ρ R (Open.cut U V.unop) r) x.val) }
  naturality := by
    intro V W i
    ext x
    exact Subtype.ext (action_res a (down_mono U i.unop.le) x.val)

theorem mono_ext (a : M ⟶ N) [Mono a] : Mono (extMap a) := by
  apply PresheafOfModules.mono_of_injective
  intro V x y he
  apply Subtype.ext
  exact Cech.inj (inferInstance : Mono a) (down U V.unop) (congrArg Subtype.val he)

end Oka.Grauert.Locality
