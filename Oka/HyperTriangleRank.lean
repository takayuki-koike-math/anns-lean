module

public import Oka.HyperArrowTriangle
public import Oka.HyperTriangleSequence
public import Oka.HyperExactRanks

/-! Two consecutive ranks of the first arrow of any distinguished triangle, measured after a right derived functor and exact realization. -/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits
open scoped Classical
namespace Oka.Grauert.Hyper.Exchange
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 126000
universe v u v' u' w w'
variable {C : Type u} [Category.{v} C] [Abelian C]
variable {D : Type u'} [Category.{v'} D] [Abelian D]
variable (F : C ⥤ D) [F.Additive]
variable [HasDerivedCategory.{w} C] [HasDerivedCategory.{w'} D] [EnoughInjectives C]
open DerivedCategory Pretriangulated Numeric
variable (R : D ⥤ ModuleCat.{0} ℂ) [R.PreservesZeroMorphisms] [R.PreservesHomology]
variable (A : Triangle (Plus C)) (h : A ∈ distTriang _)
variable {K L : CochainComplex.Plus C} (φ : K ⟶ L)

include h in
theorem triangle_rank (n : ℤ)
    (a : FiniteAt R ((derivedH F n).obj A.obj₂))
    (b : FiniteAt R ((derivedH F n).obj A.obj₃))
    (c : FiniteAt R ((derivedH F (n+1)).obj A.obj₁)) :
    size R ((derivedH F n).obj A.obj₂) + size R ((derivedH F (n+1)).obj A.obj₁) =
    size R ((derivedH F n).obj A.obj₃) + rank R ((derivedH F n).map A.mor₁) +
      rank R ((derivedH F (n+1)).map A.mor₁) := by
  let T := F.rightDerivedFunctorPlus.mapTriangle.obj A
  have t : T ∈ distTriang _ := F.rightDerivedFunctorPlus.map_distinguished _ h
  let H := Plus.homologyFunctor D 0
  have l := H.homologySequence_exact₂ T t n
  have e := H.homologySequence_exact₃ T t n (n+1) rfl
  have r := H.homologySequence_exact₁ T t n (n+1) rfl
  exact rank_middle R ⟨_,l⟩ ⟨_,e⟩ ⟨_,r⟩ a b c
end Oka.Grauert.Hyper.Exchange
