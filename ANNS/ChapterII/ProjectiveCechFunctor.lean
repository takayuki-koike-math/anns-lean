module

public import ANNS.ChapterII.ProjectiveSheafSections
public import ANNS.ChapterII.TowerLift
public import ANNS.ChapterII.CechComparisonKernel
public import Mathlib.Algebra.Homology.HomologicalComplexLimits

/-! # ANNS II.3.119, equation (89). Arbitrary products of section functors -/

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
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 150000

namespace Towers

variable (U : ι → Opens X)

def cechZ : AbSheaf X ⥤ CochainComplex (ModuleCat.{u} ℤ) ℕ where
  obj F := complex F.obj U
  map f := coeffMap U f
  map_id F := by
    ext n : 1
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    rfl
  map_comp f g := by
    ext n : 1
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    rfl

abbrev cechAb := cechZ U ⋙ forgetZ.mapHomologicalComplex _

abbrev cochains (n : ℕ) := cechAb U ⋙ HomologicalComplex.eval _ _ n

abbrev classes (n : ℕ) := cechZ U ⋙ homologyFunctor _ _ n ⋙ forgetZ

variable {F G : AbSheaf X}

theorem cochains_map (f : F ⟶ G) (n : ℕ) (a : A F U n) :
    (cochains U n).map f a = cm U f n a := rfl

theorem classes_map (f : F ⟶ G) (n : ℕ) (a : Hc F U n) :
    (classes U n).map f a = hm U f n a := rfl

variable {J : Type*} [Category* J] (D : J ⥤ AbSheaf X)

theorem preserves_cochains (n : ℕ)
    [∀ V : Opens X, PreservesLimit D (atOpen V)] :
    PreservesLimit D (cochains U n) := by
  constructor
  intro c hc
  let B := CategoryTheory.forget AddCommGrpCat.{u}
  let V := fun t : Fin (n+1) → ι ↦ meet U t
  have ha (t) := isLimitOfPreserves (atOpen (V t) ⋙ B) hc
  have hb : Nonempty (IsLimit (B.mapCone ((cochains U n).mapCone c))) := by
    apply (Types.isLimit_iff _).mpr
    intro s hs
    have h (t : Fin (n+1) → ι) :
        (fun j ↦ s j t) ∈ (D ⋙ atOpen (V t) ⋙ B).sections := by
      intro i j f
      exact congrFun (hs f) t
    choose x hx he using fun t ↦ (Types.isLimit_iff _).mp ⟨ha t⟩ _ (h t)
    exact ⟨x,fun j ↦ funext fun t ↦ hx t j,
      fun y hy ↦ funext fun t ↦ he t (y t) fun j ↦ congrFun (hy j) t⟩
  exact ⟨isLimitOfReflects B hb.some⟩

end Towers

end Comparison

end OrderedCech

end ANNS.ChapterII
