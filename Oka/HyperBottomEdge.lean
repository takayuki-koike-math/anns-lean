module

public import Oka.HyperBottomHom
public import Oka.HyperDerivedEdge
public import Oka.HyperSingle

/-! The canonical edge is invertible at the bottom of an injective complex, hence on an object placed in degree zero. -/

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
variable {X Y : C} (F : C ⥤ D) [F.Additive]
variable [HasDerivedCategory.{w} C] [HasDerivedCategory.{w'} D] [EnoughInjectives C] [PreservesFiniteLimits F]
open DerivedCategory

omit [HasDerivedCategory C] [EnoughInjectives C] in
theorem bottom_sc (K : CochainComplex C ℤ) (n : ℤ) [K.IsStrictlyGE n] :
    (K.sc n).f = 0 := by
  exact (K.isZero_of_isStrictlyGE n ((ComplexShape.up ℤ).prev n) (by simp)).eq_of_src _ _

theorem bottom_before (K : CochainComplex.Plus C) (n : ℤ) [K.obj.IsStrictlyGE n] :
    IsIso ((Plus.homologyFunctor D n).map (F.rightDerivedFunctorPlusUnit.app K) ≫
      (edge F n).app (Plus.Q.obj K)) := by
  rw [unit_edge]
  have := bottom_hom F (K.obj.sc n) (bottom_sc K.obj n)
  infer_instance

theorem bottom_resolution (I : InjectiveResolution X) :
    IsIso ((edge F 0).app (Plus.Q.obj (resolution I))) := by
  have := injective_unit F (resolution I) (fun n => inferInstanceAs (Injective (I.cochainComplex.X n)))
  have := bottom_before F (resolution I) 0
  exact IsIso.of_isIso_comp_left ((Plus.homologyFunctor D 0).map
    (F.rightDerivedFunctorPlusUnit.app (resolution I))) _

theorem edge_single (X : C) : IsIso ((edge F 0).app ((Plus.singleFunctor C 0).obj X)) := by
  have := bottom_resolution F (injectiveResolution X)
  exact IsIso.of_isIso_fac_right (edge_natural F 0 (resolutionIso (injectiveResolution X)).hom).symm
end Oka.Grauert.Hyper.Exchange
