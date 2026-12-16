module

public import ANNS.ChapterII.OrderedCech

/-! # ANNS II.3.76. Refinement maps on ordered cochains and cohomology -/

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

variable {U : ι → Opens X} {V : κ → Opens X} {W : τ → Opens X}

/-- The first family is the coarse cover. -/
structure Refinement (U : ι → Opens X) (V : κ → Opens X) where
  index : κ → ι
  le : ∀ j, V j ≤ U (index j)

def Refinement.refl (U : ι → Opens X) : Refinement U U := ⟨id,fun _ ↦ le_rfl⟩

def Refinement.comp (r : Refinement U V) (s : Refinement V W) : Refinement U W :=
  ⟨r.index ∘ s.index,fun a ↦ (s.le a).trans (r.le _)⟩

variable (P : X.Presheaf AddCommGrpCat.{u}) (r : Refinement U V)

theorem refine_le {n : ℕ} (t : Fin (n+1) → κ) :
    meet V t ≤ meet U (r.index ∘ t) := fun _ hx i ↦ r.le _ (hx i)

def pull (n : ℕ) : C P U n →ₗ[ℤ] C P V n where
  toFun c t := res P (refine_le r t) (c (r.index ∘ t))
  map_add' _ _ := by funext t; exact map_add _ _ _
  map_smul' _ _ := by funext t; exact map_zsmul _ _ _

def transformation : cosimplicial P U ⟶ cosimplicial P V where
  app m := ModuleCat.ofHom (pull P r m.len)
  naturality := by
    intro m n f
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro c
    funext t
    exact (res_res P (refine_le r t) (meet_le U f.toOrderHom (r.index ∘ t)) _).trans
      (res_res P (meet_le V f.toOrderHom t) (refine_le r (t ∘ f.toOrderHom)) _).symm

abbrev oppositeMap : oppositeObject P V ⟶ oppositeObject P U :=
  (cosimplicialSimplicialEquiv _).functor.map (transformation P r).op

def chainMap : complex P U ⟶ complex P V :=
  (HomologicalComplex.unopFunctor _ _).map
    ((alternatingFaceMapComplex _).map (oppositeMap P r)).op

theorem chainMap_apply (n : ℕ) (c : C P U n) (t : Fin (n+1) → κ) :
    (chainMap P r).f n c t = res P (refine_le r t) (c (r.index ∘ t)) := rfl

theorem chain_id (U : ι → Opens X) : chainMap P (.refl U) = 𝟙 (complex P U) := by
  ext n : 1
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro c
  funext t
  exact res_id _ (c t)

theorem chain_comp (s : Refinement V W) :
    chainMap P (r.comp s) = chainMap P r ≫ chainMap P s := by
  ext n : 1
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro c
  funext t
  exact (res_res P (refine_le s t) (refine_le r (s.index ∘ t)) _).symm

def onH (n : ℕ) : H P U n ⟶ H P V n := HomologicalComplex.homologyMap (chainMap P r) n

end OrderedCech

end ANNS.ChapterII
