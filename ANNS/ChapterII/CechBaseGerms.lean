module

public import ANNS.ChapterII.CechBaseStalk
public import ANNS.ChapterII.GoodOpenFrame

/-! # ANNS II.3.79–81. An inverse image criterion using a pair of rigid neighborhoods at each point. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 580000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.OrderedCech.Comparison.BaseMap

universe u

variable {X Y : TopCat.{u}} {U V : Opens X} {D W : Opens Y}
    {F : AbSheaf X} {G : AbSheaf Y} (f : Y ⟶ X)
open TopCat.Presheaf

def restrictSec (a : F ⟶ (push f).obj G) (i : D ≤ pre f U) :
    S F.obj U →+ S G.obj D :=
  (res G.obj i).comp (sec f a U)

theorem adjoint_germ (a : F ⟶ (push f).obj G) (y : Y) (i : D ≤ pre f U)
    (hy : y ∈ D) (s : S F.obj U) :
    (stalkFunctor AddCommGrpCat.{u} y).map (adjoint f a).hom
        ((stalkUnit f F y).hom (germ F.obj U (f y) (i hy) s)) =
      germ G.obj D y hy (restrictSec f a i s) := by
  rw [stalkUnit_germ,stalkFunctor_map_germ_apply]
  exact (congrArg (germ G.obj (pre f U) y (i hy)) (sec_unit f a U s).symm).trans
    (germ_res_apply G.obj (homOfLE i) y hy (sec f a U s)).symm

theorem rigid_germ (F : AbSheaf X) (x : X) (hx : x ∈ U)
    (basis : ∀ V : Opens X, x ∈ V → ∃ W : Opens X, x ∈ W ∧ W ≤ V ∧ ContractibleSpace W)
    (h : TopologicalComparison.RigidOn F U) :
    Function.Bijective (germ F.obj U x hx) := by
  constructor
  · intro s t he
    obtain ⟨V,hv,i,j,e⟩ := germ_eq F.obj x hx hx s t he
    obtain ⟨W,hw,k,b⟩ := basis V hv
    replace e : res F.obj i.le s = res F.obj i.le t := by
      rw [Subsingleton.elim j i] at e
      exact e
    apply (h W (k.trans i.le) b).1
    have ea := congrArg (res F.obj k) e
    simpa only [res_res] using ea
  · intro z
    obtain ⟨V,hv,s,rfl⟩ := exists_germ_eq F.obj z
    obtain ⟨W,hw,k,b⟩ := basis (U ⊓ V) ⟨hx,hv⟩
    let i := k.trans (show U ⊓ V ≤ U from inf_le_left)
    let j := k.trans (show U ⊓ V ≤ V from inf_le_right)
    obtain ⟨t,ht⟩ := (h W i b).2 (res F.obj j s)
    refine ⟨t,(germ_res_apply F.obj (homOfLE i) x hw t).symm.trans ?_⟩
    exact (congrArg (germ F.obj W x hw) ht).trans (germ_res_apply F.obj (homOfLE j) x hw s)

theorem adjoint_bijective (a : F ⟶ (push f).obj G) (y : Y) (i : D ≤ pre f U)
    (hy : y ∈ D) (hU : Function.Bijective (germ F.obj U (f y) (i hy)))
    (hD : Function.Bijective (germ G.obj D y hy))
    (e : Function.Bijective (restrictSec f a i)) :
    Function.Bijective ((stalkFunctor AddCommGrpCat.{u} y).map (adjoint f a).hom) := by
  let b := (stalkUnit f F y).hom
  have hb := (ConcreteCategory.isIso_iff_bijective b).mp inferInstance
  apply (Function.Bijective.of_comp_iff _ (hb.comp hU)).mp
  have he : ((stalkFunctor AddCommGrpCat.{u} y).map (adjoint f a).hom) ∘
      (b ∘ germ F.obj U (f y) (i hy)) =
      (germ G.obj D y hy) ∘ restrictSec f a i := funext (adjoint_germ f a y i hy)
  rw [he]
  exact hD.comp e

end ANNS.ChapterII.OrderedCech.Comparison.BaseMap
