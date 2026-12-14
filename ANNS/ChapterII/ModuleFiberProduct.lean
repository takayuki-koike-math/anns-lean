module

public import Mathlib.Algebra.Category.ModuleCat.Limits
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.PullbackCone
public import Mathlib.LinearAlgebra.Prod

/-! # ANNS II.3.30: the actual module of compatible pairs is the fiber product -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory Limits

namespace ANNS.ChapterII

universe u v
variable {R : Type u} [Ring R] {M₀ M₁ M₂ : ModuleCat.{v} R}
    (f : M₁ ⟶ M₀) (g : M₂ ⟶ M₀)

def fiberProductSubmodule : Submodule R (M₁ × M₂) :=
  (f.hom.comp (LinearMap.fst R M₁ M₂) - g.hom.comp (LinearMap.snd R M₁ M₂)).ker

theorem mem_fiberProductSubmodule (x : M₁ × M₂) :
    x ∈ fiberProductSubmodule f g ↔ f.hom x.1=g.hom x.2 :=
  sub_eq_zero

def fiberProductFst : ModuleCat.of R (fiberProductSubmodule f g) ⟶ M₁ :=
  ModuleCat.ofHom ((LinearMap.fst R M₁ M₂).comp (fiberProductSubmodule f g).subtype)

def fiberProductSnd : ModuleCat.of R (fiberProductSubmodule f g) ⟶ M₂ :=
  ModuleCat.ofHom ((LinearMap.snd R M₁ M₂).comp (fiberProductSubmodule f g).subtype)

theorem fiberProduct_condition : fiberProductFst f g ≫ f = fiberProductSnd f g ≫ g := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  exact (mem_fiberProductSubmodule f g x.val).mp x.property

def fiberProductCone : PullbackCone f g :=
  PullbackCone.mk (fiberProductFst f g) (fiberProductSnd f g) (fiberProduct_condition f g)

def fiberProductLift (s : PullbackCone f g) : s.pt ⟶ ModuleCat.of R (fiberProductSubmodule f g) :=
  ModuleCat.ofHom ((s.fst.hom.prod s.snd.hom).codRestrict _ (fun x ↦ by
    apply (mem_fiberProductSubmodule f g _).mpr
    exact congrArg (fun h : s.pt ⟶ M₀ ↦ h.hom x) s.condition))

def example_3_30 : IsLimit (fiberProductCone f g) := by
  apply PullbackCone.isLimitAux'
  intro s
  refine ⟨fiberProductLift f g s, ?_, ?_, ?_⟩
  · rfl
  · rfl
  · intro m hf hg
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    apply Prod.ext
    · exact congrArg (fun h : s.pt ⟶ M₁ ↦ h.hom x) hf
    · exact congrArg (fun h : s.pt ⟶ M₂ ↦ h.hom x) hg

theorem example_3_30_lift (s : PullbackCone f g) (x : s.pt) :
    ((example_3_30 f g).lift s).hom x =
      (⟨(s.fst.hom x, s.snd.hom x),
        (mem_fiberProductSubmodule f g _).mpr
          (congrArg (fun h : s.pt ⟶ M₀ ↦ h.hom x) s.condition)⟩ : fiberProductSubmodule f g) := rfl

end ANNS.ChapterII
