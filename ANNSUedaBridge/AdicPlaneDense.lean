module

public import ANNSUedaBridge.AdicPlaneGerm
public import ANNSUedaBridge.AdicCylinderInjection

/-! # ANNS IV.2.20. The ambient germ and the stalk of the series sheaf induce identical finite jets -/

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
namespace Cylinder.Plane
open Oka (HolGerm)
open ANNS.HolomorphicGerm
open Metric

open FormalPrinciple.Change.Tower
abbrev I : Ideal Ambient := Ideal.span {w ℂ}
abbrev D : Ideal (CommonDomain.formal.stalk (0:ℂ)) := CommonDomain.ideal 0

theorem analytic_injective : Injective analyticMap := by
  intro a b e
  apply Cylinder.injective ℂ
  exact ((commutes a).symm.trans (congrArg (CommonDomain.compare 0) e)).trans (commutes b)

theorem analytic_w : analyticMap (w ℂ) = CommonDomain.w 0 := by
  apply CommonDomain.compare_injective
  rw [commutes,CommonDomain.compare_w]
  exact (splitAxis ℂ).map_parameter

theorem extended : I.map analyticMap = D := by
  rw [I,Ideal.map_span,Set.image_singleton,analytic_w];rfl

theorem dense : DenseMap I D analyticMap where
  orders n a := by
    rw [D,CommonDomain.orders,commutes]
    exact (splitAxis ℂ).orders n a
  approx n x := by
    obtain ⟨a,e⟩ := (splitAxis ℂ).dense.approx n (CommonDomain.compare 0 x)
    refine ⟨a,?_⟩
    rw [D,CommonDomain.orders,map_sub,commutes]
    exact e

def finite (n : ℕ) : Jet I n ≃+* Jet D n := dense.jetEquiv n

def completed : Limit I ≃+* Limit D := dense.limitEquiv

theorem completed_of (a : Ambient) :
    completed (of I a) = of D (analyticMap a) :=
  FormalPrinciple.Change.Tower.ext fun _ => dense.jet_take _ _

def ambient : Limit I ≃+* PowerSeries (O 0) := Cylinder.completion ℂ

theorem compatible (x : Limit I) :
    CommonDomain.completion 0 (completed x) = ambient x := by
  apply FormalPrinciple.Change.Tower.separated (SplitParameter.axis (O 0))
  apply FormalPrinciple.Change.Tower.ext
  intro n
  have := CommonDomain.transverse_complete 0
  have b := (CommonDomain.dense 0).finite (completed x) n
  have h := (splitAxis ℂ).level_formula x n
  refine b.trans (Eq.trans ?_ h.symm)
  change (CommonDomain.dense 0).jet n (dense.jet n (level I n x)) =
    (splitAxis ℂ).dense.jet n (level I n x)
  obtain ⟨a,e⟩ := Ideal.Quotient.mk_surjective (level I n x)
  rw [← e]
  exact congrArg (take (CommonDomain.transverse 0) n) (commutes a)

end Cylinder.Plane
end
end ANNS.ChapterIV.JetTopology
