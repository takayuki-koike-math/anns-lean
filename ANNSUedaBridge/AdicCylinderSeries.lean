module

public import ANNSUedaBridge.AdicCylinderDivision

/-! # ANNS IV.2.20. The Taylor isomorphism on the completion of a multidimensional analytic germ along a coordinate hyperplane -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1760000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false

open scoped Classical
namespace Cylinder
open Oka (HolGerm)
open Oka.HolGerm Oka.Preparation
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]

open FormalPrinciple.Change.Tower
variable [FiniteDimensional ℂ V] {f : V × ℂ → ℂ}

def splitAxis (V : Type) [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V] :
    SplitParameter (Ring V) (HolGerm V) where
  base := base V
  lift := lift V
  w := w V
  div := divide
  split := split
  vanishes := zero_base V
  cancel := mul_left_cancel₀ (parameter_ne V)
  equation := identity

theorem divide_of (h : AnalyticAt ℂ f 0) :
    divide (ofFun f h) = ofFun (ySlope f) (at_zero h) := by
  apply (splitAxis V).cancel
  change w V * divide (ofFun f h) = w V * _
  rw [identity,base,lift,induced,induced]
  exact Subtype.ext (Germ.coe_eq.mpr (Eventually.of_forall fun z => (y_mul_ySlope f z).symm))

def completion (V : Type) [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V] :
    Limit (Ideal.span {w V}) ≃+* PowerSeries (HolGerm V) :=
  (splitAxis V).completion

theorem preserves (a : Ring V) :
    completion V (of (Ideal.span {w V}) a) = (splitAxis V).expansionMap a :=
  (splitAxis V).preserves a

theorem coordinate (V : Type) [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V] :
    completion V (of (Ideal.span {w V}) (w V)) = PowerSeries.X :=
  (preserves _).trans (splitAxis V).map_parameter

end Cylinder
end
end ANNS.ChapterIV.JetTopology
