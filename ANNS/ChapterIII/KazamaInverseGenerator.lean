module

public import ANNS.ChapterII.CechBaseDerived
public import ANNS.ChapterIII.KazamaMVMap

/-! # ANNS III.2.198. The canonical morphism from the free sheaf on a smaller inverse image -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 897000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Kazama.InverseImage

set_option backward.defeqAttrib.useBackward true
open ANNS.ChapterII ANNS.ChapterII.OrderedCech
open ANNS.ChapterII.OrderedCech.Comparison
open ANNS.ChapterIII.Bumping CategoryTheory.Abelian
attribute [local instance] has_ext BaseMap.left BaseMap.right BaseMap.additive
variable {X Y : TopCat.{0}} {B D : Opens Y} {G H : Opens X}
variable {F : AbSheaf X} {T : AbSheaf Y} (f : Y ⟶ X)
variable (i : B ≤ BaseMap.pre f G) (j : D ≤ BaseMap.pre f H)

theorem app_res {T' : AbSheaf Y} (k : T ⟶ T') (h : B ≤ D) (s : S T.obj D) :
    k.hom.app (op B) (OrderedCech.res T.obj h s) =
      OrderedCech.res T'.obj h (k.hom.app (op D) s) :=
  ConcreteCategory.congr_hom (k.hom.naturality (homOfLE h).op) s

def onSec (a : F ⟶ (BaseMap.push f).obj T) (s : S F.obj G) : S T.obj B :=
  OrderedCech.res T.obj i (BaseMap.sec f a G s)

theorem onSec_res (a : F ⟶ (BaseMap.push f).obj T) (l : B ≤ D) (k : G ≤ H) (s : S F.obj H) :
    onSec f i a (OrderedCech.res F.obj k s) = OrderedCech.res T.obj l (onSec f j a s) := by
  unfold onSec
  rw [BaseMap.sec_res,OrderedCech.res_res,OrderedCech.res_res]

def arrow : generator B ⟶ (BaseMap.inv f).obj (generator G) :=
  (sectionsEquiv B _).symm
    (onSec f i (BaseMap.unit f (generator G)) (sectionsEquiv G _ (𝟙 (generator G))))

theorem arrow_sec : sectionsEquiv B _ (arrow f i) =
    onSec f i (BaseMap.unit f (generator G)) (sectionsEquiv G _ (𝟙 (generator G))) :=
  (sectionsEquiv B _).apply_symm_apply _

theorem arrow_map (k : generator G ⟶ F) :
    sectionsEquiv B _ (arrow f i ≫ (BaseMap.inv f).map k) =
      onSec f i (BaseMap.unit f F) (sectionsEquiv G F k) := by
  let s := sectionsEquiv G (generator G) (𝟙 _)
  have e : k.hom.app (op G) s = sectionsEquiv G F k :=
    (sections_naturality G (𝟙 _) k).symm.trans (congrArg (sectionsEquiv G F) (Category.id_comp k))
  rw [sections_naturality,arrow_sec]
  unfold onSec
  rw [app_res]
  have t := BaseMap.sec_square f (BaseMap.unit f (generator G)) (BaseMap.unit f F)
    k ((BaseMap.inv f).map k) ((BaseMap.adj f).unit.naturality k) G s
  exact congrArg (OrderedCech.res ((BaseMap.inv f).obj F).obj i)
    (t.symm.trans (congrArg (BaseMap.sec f (BaseMap.unit f F) G) e))

theorem arrow_adjoint (a : F ⟶ (BaseMap.push f).obj T) (k : generator G ⟶ F) :
    sectionsEquiv B T ((arrow f i ≫ (BaseMap.inv f).map k) ≫ BaseMap.adjoint f a) =
      onSec f i a (sectionsEquiv G F k) := by
  rw [sections_naturality,arrow_map]
  unfold onSec
  rw [app_res,BaseMap.sec_unit f a]

theorem arrow_natural (l : B ≤ D) (k : G ≤ H) :
    Along.change l ≫ arrow f j = arrow f i ≫ (BaseMap.inv f).map (Along.change k) := by
  apply (sectionsEquiv B _).injective
  have h : sectionsEquiv G (generator H) (Along.change k) =
      OrderedCech.res (generator H).obj k (sectionsEquiv H _ (𝟙 (generator H))) := by
    simpa only [Category.comp_id] using Along.restriction_zero_degree k (𝟙 (generator H))
  rw [Along.restriction_zero_degree,arrow_sec,arrow_map,h]
  exact (onSec_res f i j (BaseMap.unit f (generator H)) l k
    (sectionsEquiv H (generator H) (𝟙 _))).symm

end ANNS.ChapterIII.Kazama.InverseImage
