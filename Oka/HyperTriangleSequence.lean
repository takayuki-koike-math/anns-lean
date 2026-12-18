module

public import Oka.HyperComparisonSequence
public import Oka.HyperDerivedSquare

/-! An exact sequence with the derived connecting maps, for any distinguished triangle of bounded-below objects. -/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits
open scoped Classical
namespace Oka.Grauert.Hyper.Exchange
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 132000
universe v u v' u' w w'
variable {C : Type u} [Category.{v} C] [Abelian C]
variable {D : Type u'} [Category.{v'} D] [Abelian D]
variable (F : C ⥤ D) [F.Additive]
variable [HasDerivedCategory.{w} C] [HasDerivedCategory.{w'} D] [EnoughInjectives C]
open DerivedCategory Pretriangulated
variable (A : Triangle (Plus C)) (h : A ∈ distTriang _)

def triangleRow : Row D where
  a n := (derivedH F n).obj A.obj₁
  b n := (derivedH F n).obj A.obj₂
  c n := (derivedH F n).obj A.obj₃
  f n := (derivedH F n).map A.mor₁
  g n := (derivedH F n).map A.mor₂
  δ n m e := derivedLink F A.mor₃ n m (by omega)

include h in
theorem triangle_exact : (triangleRow F A).Exact := by
  let T := F.rightDerivedFunctorPlus.mapTriangle.obj A
  have t : T ∈ distTriang _ := F.rightDerivedFunctorPlus.map_distinguished _ h
  let H := Plus.homologyFunctor D 0
  constructor
  · intro n m e
    exact (H.homologySequence_exact₁ T t n m e).exact_toComposableArrows
  · intro n
    exact (H.homologySequence_exact₂ T t n).exact_toComposableArrows
  · intro n m e
    exact (H.homologySequence_exact₃ T t n m e).exact_toComposableArrows

variable (S : ShortComplex (CochainComplex.Plus C)) (s : (forgetSeq S).ShortExact)

def longRow : Row D :=
  triangleRow F (Triangle.mk (Plus.Q.map S.f) (Plus.Q.map S.g) (delta S s))

theorem long_exact : (longRow F S s).Exact :=
  triangle_exact F _ (distinguished S s)
end Oka.Grauert.Hyper.Exchange
