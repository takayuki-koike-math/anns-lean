module

public import Oka.HyperStrictNaturality
public import Oka.HyperExactEdge

/-! The strict exchange with exact vertical functors is invertible on the identity, and factors the exchange of every cochain arrow. -/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits
open scoped Classical
namespace Oka.Grauert.Hyper.Exchange
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 110000
universe v u v' u' v₁ u₁ v₂ u₂ w w' w₁ w₂
variable {C : Type u} [Category.{v} C] [Abelian C]
variable {D : Type u'} [Category.{v'} D] [Abelian D]
variable {S : Type u₁} [Category.{v₁} S] [Abelian S]
variable {T : Type u₂} [Category.{v₂} T] [Abelian T]
variable [HasDerivedCategory.{w} C] [HasDerivedCategory.{w'} D]
variable [HasDerivedCategory.{w₁} S] [HasDerivedCategory.{w₂} T]
variable [EnoughInjectives C] [EnoughInjectives S] [EnoughInjectives T]
variable {J : S ⥤ T} {F : T ⥤ D} {G : S ⥤ C} {P : C ⥤ D}
variable [J.Additive] [F.Additive] [G.Additive] [P.Additive]
variable [IsIso (Hyper.comparison J F)] [IsIso (Hyper.comparison G P)]
open DerivedCategory
variable (z : J ⋙ F ≅ G ⋙ P)
variable {K L : CochainComplex.Plus T} {U V : CochainComplex.Plus S}
variable (u : K ⟶ J.mapCochainComplexPlus.obj U)
variable [PreservesFiniteLimits P]

theorem act_factor (n : ℤ) :
    (derivedH F n).map (Plus.Q.map u) ≫ act z (𝟙 (J.mapCochainComplexPlus.obj U)) n =
      act z u n := by
  have t := act_natural z u (𝟙 _) n u (𝟙 U) (by rw [CategoryTheory.Functor.map_id])
  simpa only [CategoryTheory.Functor.map_id,comp_id] using t

variable [J.PreservesHomology] [P.PreservesHomology]

theorem exact_act [IsIso u] (n : ℤ) : IsIso (act z u n) := by
  have := exact_unit J
  have := exact_edge P (G.rightDerivedFunctorPlus.obj (Plus.Q.obj U)) n
  rw [act_eq]
  unfold lifted arrow
  rw [lift_eq]
  infer_instance

def exchangeExactIso (U : CochainComplex.Plus S) (n : ℤ) :
    (derivedH F n).obj (Plus.Q.obj (J.mapCochainComplexPlus.obj U)) ≅
      P.obj ((derivedH G n).obj (Plus.Q.obj U)) :=
  let _ := exact_act z (𝟙 (J.mapCochainComplexPlus.obj U)) n
  asIso (act z (𝟙 (J.mapCochainComplexPlus.obj U)) n)
end Oka.Grauert.Hyper.Exchange
