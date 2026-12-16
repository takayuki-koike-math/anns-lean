module

public import ANNS.ChapterII.CechComparisonLimit

/-! # ANNS II.3.79(i). Naturality on the colimit of all covers -/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII

universe u

open scoped Simplicial
open _root_.AlgebraicTopology
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace OrderedCech

variable {X : TopCat.{u}} {ι κ τ : Type u}

namespace Comparison

open HomologicalComplex CategoryTheory.Abelian
attribute [local instance] has_ext
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 150000

variable {F G L : AbSheaf X} {U : ι → Opens X} {V : κ → Opens X} {n : ℕ}

theorem global_coeff_exists (f : F ⟶ G) (n : ℕ) :
    ∃! k : Global F n ⟶ Global G n, ∀ {ι : Type u} (U : ι → Opens X) (h : iSup U = ⊤),
      leg F.obj n h ≫ k = forgetZ.map (hm U f n) ≫ leg G.obj n h := by
  apply universal
  intro ι κ U V hu hv r
  have w : onH F.obj r n ≫ hm V f n = hm U f n ≫ onH G.obj r n := by
    unfold hm onH
    rw [← homologyMap_comp,← homologyMap_comp,coeff_refine]
  rw [← Category.assoc,← Functor.map_comp,w,Functor.map_comp,Category.assoc,
    leg_refine G.obj n hu hv r]

def globalCoeff (f : F ⟶ G) (n : ℕ) : Global F n ⟶ Global G n :=
  (global_coeff_exists f n).choose

theorem globalCoeff_leg (f : F ⟶ G) (n : ℕ) (hu : iSup U = ⊤) (z : Hc F U n) :
    globalCoeff f n (leg F.obj n hu z) = leg G.obj n hu (hm U f n z) := by
  have e := ConcreteCategory.congr_hom ((global_coeff_exists f n).choose_spec.1 U hu) z
  rw [ConcreteCategory.comp_apply,ConcreteCategory.comp_apply] at e
  exact e

theorem global_natural (f : F ⟶ G) (n : ℕ) (z : Global F n) :
    globalMap G n (globalCoeff f n z) = Sheaf.H.map f n (globalMap F n z) := by
  obtain ⟨D,y,rfl⟩ := global_rep F n z
  rw [globalCoeff_leg,global_apply,global_apply,kappa_natural]

theorem globalCoeff_comp (f : F ⟶ G) (g : G ⟶ L) (n : ℕ) :
    globalCoeff (f ≫ g) n = globalCoeff f n ≫ globalCoeff g n := by
  ext z
  obtain ⟨D,y,rfl⟩ := global_rep F n z
  obtain ⟨a,ha,rfl⟩ := cl_surj y
  rw [ConcreteCategory.comp_apply,globalCoeff_leg,globalCoeff_leg,globalCoeff_leg,
    cl_cm,cl_cm,cl_cm]
  exact congrArg (leg L.obj n D.total) (cl_eq_mk _ _ _ _ (cm_comp f g a).symm)

theorem globalCoeff_id (F : AbSheaf X) (n : ℕ) : globalCoeff (𝟙 F) n = 𝟙 _ := by
  ext z
  obtain ⟨D,y,rfl⟩ := global_rep F n z
  obtain ⟨a,ha,rfl⟩ := cl_surj y
  rw [globalCoeff_leg,cl_cm]
  rfl

def globalFunctor (X : TopCat.{u}) (n : ℕ) : AbSheaf X ⥤ AddCommGrpCat.{u} where
  obj F := Global F n
  map f := globalCoeff f n
  map_id F := globalCoeff_id F n
  map_comp f g := globalCoeff_comp f g n

end Comparison

end OrderedCech

end ANNS.ChapterII
