module

public import ANNS.ChapterI.DiscreteCousin
public import ANNS.ChapterI.CousinGauge

/-! # I.8.44: flat cocycles on a simply connected base are trivial

The proof lifts the identity map to the actual discrete principal covering.
The resulting section has locally constant chart coordinates. Their inverses
give a locally constant gauge in which every transition is the identity.
No path-independence or global frame hypothesis is assumed.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Bundle Topology

namespace ANNS.CousinData.Cocycle

variable {ι X G : Type*} [TopologicalSpace X] [Group G] [TopologicalSpace G]
  [SimplyConnectedSpace X] [LocallyPathConnectedSpace X] (c : Cocycle ι X G)

theorem discrete_global_coordinates [DiscreteTopology G] :
    ∃ a : ι → X → G,(∀ i,IsLocallyConstant (fun x : c.U i ↦ a i x)) ∧
      ∀ i j x,x ∈ c.U i → x ∈ c.U j → a i x=c.transition i j x*a j x := by
  let x₀ : X := Classical.arbitrary X
  obtain ⟨e₀,he₀⟩ := c.projection_surjective (F := G) x₀
  obtain ⟨s,hs,_⟩ := (c.isCoveringMap_projection (F := G)).existsUnique_continuousMap_lifts
    (ContinuousMap.id X) x₀ e₀ he₀
  have hproj (x : X) : c.projection (s x)=x := congrFun hs.2 x
  let a : ι → X → G := fun i x ↦ (c.localTrivialization i (s x)).2
  refine ⟨a,?_,?_⟩
  · intro i
    apply (IsLocallyConstant.iff_continuous _).mpr
    have hca : ContinuousOn (a i) (c.U i) :=
      ((c.localTrivialization i).continuousOn.comp s.continuous.continuousOn
      (fun x hx ↦ (c.localTrivialization i).mem_source.mpr (by rwa [hproj]))).snd
    exact continuousOn_iff_continuous_domRestrict.mp hca
  · intro i j x hi hj
    have he := c.coordinate_change i j (s x)
      (by rwa [hproj]) (by rwa [hproj])
    simpa only [hproj,smul_eq_mul] using he

theorem discrete_trivializing_gauge [DiscreteTopology G] :
    ∃ ψ : ι → X → G,(∀ i,IsLocallyConstant (fun x : c.U i ↦ ψ i x)) ∧
      ∀ i j x,x ∈ c.U i → x ∈ c.U j → ψ i x*c.transition i j x*(ψ j x)⁻¹=1 := by
  obtain ⟨a,ha,hrel⟩ := c.discrete_global_coordinates
  refine ⟨fun i x ↦ (a i x)⁻¹,fun i ↦ (ha i).comp Inv.inv,?_⟩
  intro i j x hi hj
  change (a i x)⁻¹*c.transition i j x*((a j x)⁻¹)⁻¹=1
  rw [hrel i j x hi hj]
  group

theorem flat_trivializing_gauge (hc : c.IsFlat) :
    ∃ ψ : ι → X → G,(∀ i,IsLocallyConstant (fun x : c.U i ↦ ψ i x)) ∧
      ∀ i j x,x ∈ c.U i → x ∈ c.U j → ψ i x*c.transition i j x*(ψ j x)⁻¹=1 := by
  obtain ⟨ψ,hψ,hrel⟩ := (c.discrete hc).discrete_trivializing_gauge
  refine ⟨fun i x ↦ discreteGroupEquiv G (ψ i x),
    fun i ↦ (hψ i).comp (discreteGroupEquiv G),?_⟩
  intro i j x hi hj
  have he := congrArg (discreteGroupEquiv G) (hrel i j x hi hj)
  have ht : discreteGroupEquiv G ((c.discrete hc).transition i j x)=c.transition i j x := rfl
  simpa only [map_mul,map_inv,map_one,ht] using he

end ANNS.CousinData.Cocycle
