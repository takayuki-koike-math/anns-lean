module

public import ANNS.ChapterI.FlatProjectionSubmersion
public import ANNS.ChapterI.SmoothLocalProjection
public import ANNS.ChapterI.HorizontalImmersionCriterion

/-! # I.8.68. Locally constant fiber coordinates give horizontal immersions -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
open Set Function TopologicalSpace Filter Topology
open scoped ContDiff Manifold

namespace ANNS.CousinData.Cocycle

open Bundle

variable {ι X G F : Type*} [TopologicalSpace X] [Group G] [TopologicalSpace G]
    [MulAction G F] (c : Cocycle ι X G)
variable [TopologicalSpace F] [ContinuousSMul G F]

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace E X]
    [IsManifold 𝓘(ℝ,E) ∞ X] [NormedAddCommGroup H] [NormedSpace ℝ H] [ChartedSpace H F]
    [IsManifold 𝓘(ℝ,H) ∞ F] (hc : c.IsFlat) (ha : ∀ g : G, ContMDiff 𝓘(ℝ,H) 𝓘(ℝ,H) ∞ (fun v : F ↦ g • v))

attribute [local instance] flatProductCharted flatProductSmooth
local notation "𝒜" => c.smoothPresentation E hc ha

open SmoothModels

variable (E) {Y : Type*} [TopologicalSpace Y]

/-- The leaf projects locally homeomorphically onto the base. Its lifted manifold
structure makes the horizontal map into the original smooth bundle an immersion. -/
theorem horizontal_immersion {p : Y → X} (hp : IsLocalHomeomorph p)
    (g : Y → c.TotalSpace (F := F))
    (hg : ∀ y,∃ i v, ∀ᶠ z in 𝓝 y, c.projection (g z) ∈ c.U i ∧ c.flatChart i (g z)=(p z,v)) :
    letI := (overBase E hp).chartedSpace
    letI := (𝒜).chartedSpace
    Manifold.IsImmersion 𝓘(ℝ,E) 𝓘(ℝ,E × H) ∞ g := by
  let := (overBase E hp).chartedSpace
  let := (overBase E hp).isManifold
  let := (𝒜).chartedSpace
  let := (𝒜).isManifold
  refine Manifold.IsImmersionOfComplement.isImmersion (F := H) ?_
  intro y
  obtain ⟨i,v,hy⟩ := hg y
  let a := (overBase E hp).chart y (p y)
  let b := (𝒜).chart i (p y,v)
  have he : ⇑((overBase E hp).piece y)=p := hp.localInverseAt_symm y
  have hm : y ∈ a.source := by
    refine ⟨hp.self_mem_localInverseAt_target,?_⟩
    change (overBase E hp).piece y y ∈ (chartAt E (p y)).source
    rw [he]
    exact mem_chart_source _ _
  refine horizontal_at g y a b ((overBase E hp).maximal _ _) ((𝒜).maximal _ _) hm
    (chartAt H v v) ?_
  filter_upwards [hy,a.open_source.mem_nhds hm] with z hz hza
  have hsource : p z ∈ (chartAt E (p y)).source := by
    rw [← congrFun he z]
    exact hza.2
  refine ⟨⟨?_,?_⟩,?_⟩
  · exact (c.localTrivialization i).mem_source.mpr hz.1
  · change c.flatChart i (g z) ∈ (chartAt (E × H) (p y,v)).source
    rw [hz.2]
    exact ⟨hsource,mem_chart_source H v⟩
  · change chartAt (E × H) (p y,v) (c.flatChart i (g z))=
      (chartAt E (p y) ((overBase E hp).piece y z),chartAt H v v)
    rw [hz.2,he]
    rfl

end ANNS.CousinData.Cocycle
