module

public import Oka.SubsetCoherence
public import Oka.ManifoldThird

/-! Oka III over the reduced structure sheaf on a locally analytic subspace. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Intrinsic
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X]
variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ X]
open AnalyticSheaf SiteSections Third
variable (E) (Z S : Set X)

open Second FiniteMap

omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ X] in
theorem regular_subset : regularLocus E Z ⊆ Z := by
  intro p hp
  have hz : (chartAt E p).symm (chartAt E p p) ∈ Z := hp.1
  rwa [(chartAt E p).left_inv (mem_chart_source E _)] at hz

abbrev weakHolomorphic := along E Z (regularLocus E Z) (regular_subset E Z)

/-- This intrinsic version only requires local equations at points of Z. -/
def AnalyticSubspace : Prop :=
  ∀ p ∈ Z, AnalyticSetAt ((chartAt E p).symm ⁻¹' Z) (chartAt E p p)

theorem oka_third (h : AnalyticSubspace E Z) :
    Coherent (structureOn E Z) (weakHolomorphic E Z) := by
  apply weakSheaf_coherent
  intro x hx
  have hp := mem_chart_source E x
  exact chart_criterion hp ((okaIII (h x hx)).congr (regular_chart_germ hp))

theorem oka_third_flat (T : Set E) (h : ∀ p ∈ T, AnalyticSetAt T p) :
    Coherent (structureOn E T) (weakHolomorphic E T) :=
  oka_third E T h

theorem oka_third_on (D : Opens X) (T : Set D) (hc : IsClosed T)
    (h : LocallyAnalytic (E := E) D T) :
    Coherent (structureOn E (ambientSubset D T)) (weakHolomorphic E (ambientSubset D T)) := by
  apply oka_third
  rintro _ ⟨p,_,rfl⟩
  exact analytic_in_chart D T hc h p

theorem coherent_regular {T : Set E} {p : E} (h : AnalyticSetAt T p) (hp : p ∈ T) :
    CoherentAt T p := by
  constructor
  · refine ⟨Unit,inferInstance,fun _ _ => 1,fun _ => weak_of_analytic _ analyticAt_const,?_⟩
    filter_upwards [analytic_near h] with q hq f hf
    by_cases hz : q ∈ T
    · obtain ⟨g,hg,he⟩ := hf.reg hz
      refine ⟨fun _ => g,fun _ => hg,?_⟩
      filter_upwards [he] with z hz hs using by simp [hz hs]
    · refine ⟨fun _ _ => 0,fun _ => analyticAt_const,?_⟩
      filter_upwards [analytic_away hq hz] with z hz hs using (hz hs).elim
  · intro I _ F hF
    have hs : Concentrated id T p p := by
      intro A hA
      filter_upwards [hA] with x hx z hz
      rwa [show z = x from hz.2]
    apply restrict_congr (local_relations hs rfl h analyticAt_id F (fun i => (hF i).reg hp))
    exact Eventually.of_forall fun x v =>
      ⟨fun he hx => he x hx rfl,fun he z hz e => by
        change z = x at e
        subst z
        exact he hz⟩

theorem structure_coherent (h : AnalyticSubspace E Z) :
    Coherent (structureOn E Z) (SheafOfModules.unit (structureOn E Z)) := by
  have hc : ∀ p ∈ Z, ChartCriterion E Z p := by
    intro p hp
    have hx := mem_chart_source E p
    apply chart_criterion hx
    apply coherent_regular E (h p hp)
    rwa [mem_preimage,(chartAt E p).left_inv hx]
  exact weakSheaf_coherent E Z Z subset_rfl hc

end Oka.Intrinsic
