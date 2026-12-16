module

public import ANNS.ChapterII.RingedFrame

/-! # II.3.103–104. Gluing compatible local linear maps -/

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

theorem res_comp (h : D ≤ T) (k : T ≤ U) (a : sec M U) :
    resM h (resM k a) = resM (h.trans k) a :=
  (M.val.map_comp_apply (homOfLE k).op (homOfLE h).op a).symm

theorem res_add (h : D ≤ T) (a b : sec M T) :
    resM h (a+b) = resM h a + resM h b := map_add _ _ _

theorem res_smul (h : D ≤ T) (r : R X T) (a : sec M T) :
    resM h (r • a) = resR h r • resM h a :=
  (M.val.map (homOfLE h).op).hom.map_smul r a

theorem sec_ext (hp : iSup P = ⊤) (a b : sec M T)
    (h : ∀ i, resM (inf_le_left : T ⊓ P i ≤ T) a = resM inf_le_left b) : a = b :=
  TopCat.Sheaf.eq_of_locally_eq' ((SheafOfModules.toSheaf.{u} (ring X)).obj M) (fun i ↦ T ⊓ P i) T (fun _ ↦ homOfLE inf_le_left)
    (inter_cover hp T) a b h

structure LocalMap (M N : Modules.Mod X) (P : ι → Opens X) where
  map (i : ι) {T : Opens X} : T ≤ P i → sec M T →ₗ[R X T] sec N T
  natural (i : ι) {D T : Opens X} (h : T ≤ P i) (k : D ≤ T) (a : sec M T) :
    resM k (map i h a) = map i (k.trans h) (resM k a)
  agree (i j : ι) {T : Opens X} (h : T ≤ P i) (k : T ≤ P j) (a : sec M T) :
    map i h a = map j k a

namespace LocalMap
variable (f : LocalMap M N P) (hp : iSup P = ⊤)

def patch (a : sec M T) (i : ι) : sec N (T ⊓ P i) :=
  f.map i inf_le_right (resM inf_le_left a)

theorem compatible (a : sec M T) :
    TopCat.Presheaf.IsCompatible N.val.presheaf (fun i ↦ T ⊓ P i) (f.patch a) := by
  intro i j
  change resM inf_le_left (f.patch a i) = resM inf_le_right (f.patch a j)
  unfold patch
  rw [f.natural,f.natural,res_comp,res_comp]
  exact f.agree _ _ _ _ _

include hp in
theorem glue (a : sec M T) : ∃ b : sec N T, ∀ i,
    resM (inf_le_left : T ⊓ P i ≤ T) b = f.patch a i :=
  (TopCat.Sheaf.existsUnique_gluing' ((SheafOfModules.toSheaf.{u} (ring X)).obj N) (fun i ↦ T ⊓ P i) T (fun _ ↦ homOfLE inf_le_left)
    (inter_cover hp T) _ (f.compatible a)).exists

def app (a : sec M T) : sec N T := (f.glue hp a).choose

theorem formula (a : sec M T) (i : ι) {D : Opens X} (h : D ≤ T) (k : D ≤ P i) :
    resM h (f.app hp a) = f.map i k (resM h a) := by
  have e := congrArg (resM (le_inf h k)) ((f.glue hp a).choose_spec i)
  unfold patch at e
  rw [res_comp,f.natural,res_comp] at e
  exact e

def lin (T : Opens X) : sec M T →ₗ[R X T] sec N T where
  toFun a := f.app hp a
  map_add' a b := by
    apply sec_ext hp
    intro i
    rw [res_add, f.formula hp _ i _ inf_le_right, f.formula hp _ i _ inf_le_right,
      f.formula hp _ i _ inf_le_right, res_add, map_add]
  map_smul' r a := by
    apply sec_ext hp
    intro i
    change _ = resM _ (r • _)
    rw [res_smul, f.formula hp _ i _ inf_le_right, f.formula hp _ i _ inf_le_right,
      res_smul, map_smul]

theorem natural_app (h : D ≤ T) (a : sec M T) :
    f.app hp (resM h a) = resM h (f.app hp a) := by
  apply sec_ext hp
  intro i
  rw [res_comp,f.formula hp _ i _ inf_le_right,f.formula hp _ i _ inf_le_right,res_comp]

def hom : M ⟶ N where
  val := {
    app X := ModuleCat.ofHom (f.lin hp X.unop)
    naturality := by
      intro A B g
      ext a
      exact f.natural_app hp g.unop.le a }

end LocalMap
end Descent
end ANNS.ChapterII.Ringed
