module

public import Oka.NormalizeAxesFibre

/-! Analyticity and smoothness of the two marked sheets and holomorphy of the projection. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Normalize
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan Second FiniteMap
variable (E F : Type) [NormedAddCommGroup E] [NormedAddCommGroup F]
variable [NormedSpace ℂ E] [NormedSpace ℂ F] [FiniteDimensional ℂ E] [FiniteDimensional ℂ F]

namespace TwoAxes

theorem separated_analytic (p : (E × F) × ℂ) : AnalyticSetAt (separated E F) p := by
  have l : AnalyticAt ℂ (fun z : (E × F) × ℂ => (z.1.2,z.2)) p :=
    (analyticAt_snd.comp analyticAt_fst).prod analyticAt_snd
  have r : AnalyticAt ℂ (fun z : (E × F) × ℂ => (z.1.1,z.2 - 1)) p :=
    (analyticAt_fst.comp analyticAt_fst).prod (analyticAt_snd.sub analyticAt_const)
  apply Third.analytic_congr
    (FiniteMap.image_union (Crossing.vector_zero l) (Crossing.vector_zero r))
  exact Eventually.of_forall fun z => by simp [separated,Prod.ext_iff,sub_eq_zero]

omit [FiniteDimensional ℂ E] [FiniteDimensional ℂ F] in
theorem smooth (z : separated E F) : z.val ∈ Third.smooth (separated E F) := by
  refine ⟨z.property,?_⟩
  rcases z.property with ⟨_,k⟩|⟨_,k⟩
  · refine ⟨fun v => ((v.1.1,0),0),
      ((analyticAt_fst.comp analyticAt_fst).prod analyticAt_const).prod analyticAt_const,?_⟩
    filter_upwards [continuousAt_snd.eventually_ne (x := z.val) (show z.val.2 ≠ 1 by rw [k]; exact zero_ne_one)]
      with v hv
    refine ⟨Or.inl ⟨rfl,rfl⟩,fun h => ?_⟩
    obtain ⟨a,b⟩ := Or.resolve_right h fun i => hv i.2
    exact Prod.ext (Prod.ext rfl a.symm) b.symm
  refine ⟨fun v => ((0,v.1.2),1),
    (analyticAt_const.prod (analyticAt_snd.comp analyticAt_fst)).prod analyticAt_const,?_⟩
  filter_upwards [continuousAt_snd.eventually_ne (x := z.val) (show z.val.2 ≠ 0 by rw [k]; exact one_ne_zero)]
    with v hv
  refine ⟨Or.inr ⟨rfl,rfl⟩,fun h => ?_⟩
  obtain ⟨a,b⟩ := Or.resolve_left h fun i => hv i.2
  exact Prod.ext (Prod.ext a.symm rfl) b.symm

abbrev source := Stein.subspace (separated E F)
abbrev target := Stein.subspace (Crossing.axes E F)

def morphism : Grauert.Map (source E F) (target E F) (projection E F) :=
  setMap (fun z _ => separated_analytic E F z) (fun z _ => Crossing.analytic E F z)
    (show OnSets (forgetMark E F) from
      fun _ => ⟨Prod.fst,analyticAt_fst,Eventually.of_forall fun _ => rfl⟩) (cont E F)

end TwoAxes
end Oka.Grauert.Normalize
