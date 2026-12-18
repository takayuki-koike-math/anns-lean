module

public import Oka.HyperTriangulated

/-! Reflection of zero objects and isomorphisms for triangulated functors on a cohomologically defined subcategory. -/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits HomologicalComplex Pretriangulated Triangulated
open scoped Classical
namespace Oka.Grauert.Hyper
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 128000
universe v u v' u' w w'
variable {C : Type u} [Category.{v} C] [Abelian C]
variable {D : Type u'} [Category.{v'} D] [Abelian D]
variable [HasDerivedCategory.{w} C] [HasDerivedCategory.{w'} D]
variable (G : DerivedCategory.Plus C ⥤ DerivedCategory.Plus D)
variable {K L : DerivedCategory.Plus C} {P : C → Prop}

theorem le_iff (M : DerivedCategory.Plus C) (n : ℤ) :
    M.IsLE n ↔ ∀ i : ℤ, n < i → IsZero (coh M i) :=
  (DerivedCategory.Plus.isLE_ι_obj_iff M n).symm.trans (DerivedCategory.isLE_iff _ _)

theorem ge_iff (M : DerivedCategory.Plus C) (n : ℤ) :
    M.IsGE n ↔ ∀ i : ℤ, i < n → IsZero (coh M i) :=
  (DerivedCategory.Plus.isGE_ι_obj_iff M n).symm.trans (DerivedCategory.isGE_iff _ _)

theorem Stable.reflects [G.CommShift ℤ] [G.IsTriangulated] (s : Stable P)
    (r : ∀ M, onCohomology P M → IsZero (G.obj M) → IsZero M)
    (x : onCohomology P K) (y : onCohomology P L) (f : K ⟶ L) :
    IsIso (G.map f) ↔ IsIso f := by
  refine ⟨fun e => ?_,fun _ => G.map_isIso f⟩
  obtain ⟨Z,g,h,d⟩ := distinguished_cocone_triangle f
  let T := Triangle.mk f g h
  have c : onCohomology P Z := s.cone T d x y
  have b := G.map_distinguished T d
  exact (T.isZero₃_iff_isIso₁ d).mp (r Z c
    (((G.mapTriangle.obj T).isZero₃_iff_isIso₁ b).mpr e))
end Oka.Grauert.Hyper
