module

public import ANNS.ChapterII.CechBaseCochain
public import ANNS.ChapterII.CechGlobalCoefficients

/-! # ANNS II.3.79–81. The induced morphism on global Čech cohomology. -/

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

open HomologicalComplex CategoryTheory.Abelian
attribute [local instance] has_ext enough
variable {X Y Z : TopCat.{u}} {ι κ τ : Type u}
    {U : ι → Opens X} {V : κ → Opens X} {n m : ℕ}
    {F F' : AbSheaf X} {G G' : AbSheaf Y} {B : AbSheaf Z}

variable (f : Y ⟶ X) (a : F ⟶ (push f).obj G)


def legMap (n : ℕ) (hu : iSup U = ⊤) :
    group F.obj n U ⟶ Global G n :=
  AddCommGrpCat.ofHom (onCoh f a U n).hom.toAddMonoidHom ≫ leg G.obj n (cover f hu)

theorem global_exists (n : ℕ) :
    ∃! k : Global F n ⟶ Global G n,
      ∀ {ι : Type u} (U : ι → Opens X) (hu : iSup U = ⊤),
        leg F.obj n hu ≫ k = legMap f a n hu := by
  apply universal
  intro ι κ U V hu hv r
  apply ConcreteCategory.hom_ext
  intro x
  change leg G.obj n (cover f hv) (onCoh f a V n (onH F.obj r n x)) =
    leg G.obj n (cover f hu) (onCoh f a U n x)
  rw [onCoh_pull,leg_apply _ _ (cover f hu) (cover f hv)]

def pullGlobal (n : ℕ) : Global F n ⟶ Global G n := (global_exists f a n).choose

theorem pullGlobal_leg (hu : iSup U = ⊤) (x : Hc F U n) :
    pullGlobal f a n (leg F.obj n hu x) =
      leg G.obj n (cover f hu) (onCoh f a U n x) :=
  ConcreteCategory.congr_hom ((global_exists f a n).choose_spec.1 U hu) x

theorem pullGlobal_square (b : F' ⟶ (push f).obj G') (k : F ⟶ F') (l : G ⟶ G')
    (h : k ≫ b = a ≫ (push f).map l) (x : Global F n) :
    pullGlobal f b n (globalCoeff k n x) = globalCoeff l n (pullGlobal f a n x) := by
  obtain ⟨D,z,rfl⟩ := global_rep F n x
  rw [globalCoeff_leg,pullGlobal_leg,pullGlobal_leg,globalCoeff_leg,onCoh_square f a b k l h]

end ANNS.ChapterII.OrderedCech.Comparison.BaseMap
