module

public import ANNS.ChapterII.LerayLocalLifts
public import ANNS.ChapterII.DegreeOneRefinementTest
public import Mathlib.Algebra.Homology.ConcreteCategory
public import Mathlib.CategoryTheory.Abelian.Exact

/-! # ANNS II.3.80. Short exact sequences of ordered Čech complexes -/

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

open HomologicalComplex

set_option maxHeartbeats 900000
variable (U : ι → Opens X) {F G : AbSheaf X}

def coeffTrans (f : F ⟶ G) : cosimplicial F.obj U ⟶ cosimplicial G.obj U where
  app m := ModuleCat.ofHom {
    toFun := fun c t ↦ f.hom.app (op (meet U t)) (c t)
    map_add' := by intro c d; funext t; exact map_add _ _ _
    map_smul' := by intro a c; funext t; exact map_zsmul _ _ _ }
  naturality := by
    intro m n g
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro c
    funext t
    exact ConcreteCategory.congr_hom (f.hom.naturality (homOfLE (meet_le U g.toOrderHom t)).op)
      (c (t ∘ g.toOrderHom))

def coeffMap (f : F ⟶ G) : complex F.obj U ⟶ complex G.obj U :=
  (HomologicalComplex.unopFunctor _ _).map ((alternatingFaceMapComplex _).map
    ((cosimplicialSimplicialEquiv _).functor.map (coeffTrans U f).op)).op

theorem coeffMap_apply (f : F ⟶ G) (n : ℕ) (c : C F.obj U n) (t : Fin (n+1) → ι) :
    (coeffMap U f).f n c t = f.hom.app (op (meet U t)) (c t) := rfl

variable (T : ShortComplex (AbSheaf X))

def coeffSequence : ShortComplex (CochainComplex (ModuleCat.{u} ℤ) ℕ) :=
  ShortComplex.mk (coeffMap U T.f) (coeffMap U T.g) (by
    ext n : 1
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro c
    funext t
    let E := sheafToPresheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u} ⋙
      (CategoryTheory.evaluation _ _).obj (op (meet U t))
    exact ConcreteCategory.congr_hom (T.map E).zero (c t))

theorem coeff_short_exact (h : T.ShortExact) (hl : Leray T.X₁ U) :
    (coeffSequence U T).ShortExact := by
  apply (shortExact_iff_degreewise_shortExact _).mpr
  intro n
  let E := fun D : Opens X ↦ sheafToPresheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u} ⋙
    (CategoryTheory.evaluation _ _).obj (op D)
  have hx (D : Opens X) := (CategoryTheory.Functor.preservesFiniteLimits_iff_forall_exact_map_and_mono
    (E D)).mp inferInstance T h
  refine ShortComplex.ShortExact.mk' ((ShortComplex.moduleCat_exact_iff _).mpr ?_)
    ((ModuleCat.mono_iff_injective _).mpr ?_) ((ModuleCat.epi_iff_surjective _).mpr ?_)
  · intro y hy
    have he (t : Fin (n+1) → ι) : ∃ x, T.f.hom.app (op (meet U t)) x = y t :=
      (ShortComplex.ab_exact_iff _).mp (hx (meet U t)).1 (y t) (congrFun hy t)
    choose x hx using he
    exact ⟨x,funext hx⟩
  · intro a b he
    funext t
    exact (AddCommGrpCat.mono_iff_injective _).mp (hx (meet U t)).2 (congrFun he t)
  · intro c
    choose b hb using fun t ↦ leray_lifts h hl n t (c t)
    exact ⟨b,funext hb⟩

end OrderedCech

end ANNS.ChapterII
