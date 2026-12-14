module

public import ANNS.ChapterI.FlatSimplyConnectedGauge
public import ANNS.ChapterI.CocycleTrivialProduct

/-! # I.8.44: the actual global trivialization of a flat bundle

The locally constant gauge constructed by covering lifts gives an actual
homeomorphism from the glued bundle to X times F, preserving the projection.
In every chart its fiber map is action by that gauge. Thus for a linear
structure group it is a linear, flat trivialization in the original topology.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Bundle Topology

namespace ANNS.CousinData.Cocycle

variable {ι X G F : Type*} [TopologicalSpace X] [Group G] [TopologicalSpace G]
  [SimplyConnectedSpace X] [LocallyPathConnectedSpace X] (c : Cocycle ι X G) (hc : c.IsFlat)

def flatGauge : ι → X → G := (c.flat_trivializing_gauge hc).choose

theorem flatGauge_locallyConstant (i : ι) : IsLocallyConstant (fun x : c.U i ↦ c.flatGauge hc i x) :=
  (c.flat_trivializing_gauge hc).choose_spec.1 i

theorem flatGauge_continuousOn (i : ι) : ContinuousOn (c.flatGauge hc i) (c.U i) :=
  continuousOn_iff_continuous_domRestrict.mpr (c.flatGauge_locallyConstant hc i).continuous

theorem flatGauge_transition (i j : ι) (x : X) (hi : x ∈ c.U i) (hj : x ∈ c.U j) :
    c.flatGauge hc i x*c.transition i j x*(c.flatGauge hc j x)⁻¹=1 :=
  (c.flat_trivializing_gauge hc).choose_spec.2 i j x hi hj

variable [IsTopologicalGroup G] [TopologicalSpace F] [MulAction G F] [ContinuousSMul G F]

def flatHomeomorph : c.TotalSpace (F := F) ≃ₜ X × F :=
  (c.gaugeHomeomorph (c.flatGauge hc) (c.flatGauge_continuousOn hc)).trans
    ((c.gauge (c.flatGauge hc) (c.flatGauge_continuousOn hc)).identityTransitionHomeomorph
      (c.flatGauge_transition hc))

theorem flatHomeomorph_projection (z : c.TotalSpace (F := F)) :
    (c.flatHomeomorph hc z).1=c.projection z := by
  change ((c.gauge (c.flatGauge hc) (c.flatGauge_continuousOn hc)).identityTransitionHomeomorph
    (c.flatGauge_transition hc) (c.gaugeHomeomorph _ _ z)).1=c.projection z
  rw [identityTransitionHomeomorph_projection,gaugeHomeomorph_projection]

theorem flatHomeomorph_chart (i : ι) (x : c.U i) (v : F) :
    c.flatHomeomorph hc (c.chartLift i (x,v))=(x.val,c.flatGauge hc i x • v) := by
  have hg := c.gaugeHomeomorph_gluingMap (c.flatGauge hc) (c.flatGauge_continuousOn hc)
    (F := F) ⟨i,(x,v)⟩
  change c.gaugeHomeomorph _ _ (c.chartLift i (x,v))=
    (c.gauge (c.flatGauge hc) (c.flatGauge_continuousOn hc)).chartLift i (x,c.flatGauge hc i x • v) at hg
  change (c.gauge (c.flatGauge hc) (c.flatGauge_continuousOn hc)).identityTransitionHomeomorph (c.flatGauge_transition hc)
    (c.gaugeHomeomorph _ _ (c.chartLift i (x,v)))=_
  rw [hg,identityTransitionHomeomorph_chart]

def flatSection (v : F) : C(X,c.TotalSpace (F := F)) :=
  ⟨fun x ↦ (c.flatHomeomorph hc).symm (x,v),
    (c.flatHomeomorph hc).symm.continuous.comp (continuous_id.prodMk continuous_const)⟩

theorem flatSection_projection (v : F) (x : X) : c.projection (c.flatSection hc v x)=x := by
  rw [← c.flatHomeomorph_projection hc]
  exact congrArg Prod.fst ((c.flatHomeomorph hc).apply_symm_apply (x,v))

theorem flatSection_chart (v : F) (i : ι) (x : c.U i) :
    (c.localTrivialization i (c.flatSection hc v x)).2=(c.flatGauge hc i x)⁻¹ • v := by
  have he := c.flatHomeomorph_chart hc i x ((c.flatGauge hc i x)⁻¹ • v)
  rw [smul_inv_smul] at he
  have hs : c.flatSection hc v x=c.chartLift i (x,(c.flatGauge hc i x)⁻¹ • v) := by
    apply (c.flatHomeomorph hc).injective
    exact ((c.flatHomeomorph hc).apply_symm_apply (x.val,v)).trans he.symm
  rw [hs,c.chartLift_transition i i x.property x.property,c.transition_self i x.property,one_smul]

theorem flatSection_coordinates_locallyConstant (v : F) (i : ι) :
    IsLocallyConstant (fun x : c.U i ↦ (c.localTrivialization i (c.flatSection hc v x)).2) := by
  have h := (c.flatGauge_locallyConstant hc i).comp (fun g : G ↦ g⁻¹ • v)
  simpa only [c.flatSection_chart hc v i,Function.comp_def] using h

end ANNS.CousinData.Cocycle
