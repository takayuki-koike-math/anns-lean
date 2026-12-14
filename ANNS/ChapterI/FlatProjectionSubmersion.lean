module

public import ANNS.ChapterI.SmoothFlatPresentation
public import ANNS.ChapterI.RegularSubmersion

/-! # I.8.68. The projection is smooth with split surjective differential -/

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

variable (E)

def localGraph (i : ι) (v : F) (x : X) := (c.flatChart i).symm (x,v)

theorem localGraph_smooth (i : ι) (v : F) : letI := (𝒜).chartedSpace
    ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,E × H) ∞ (c.localGraph i v) (c.U i) := by
  let := (𝒜).chartedSpace
  have h : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,E × H) ∞ (fun x : X ↦ (x,v)) := by
    rw [modelWithCornersSelf_prod]
    exact contMDiff_id.prodMk contMDiff_const
  exact ((𝒜).smooth_inverse i).comp h.contMDiffOn (fun _ hx ↦ ⟨hx,trivial⟩)

theorem smooth_projection : letI := (𝒜).chartedSpace
    ContMDiff 𝓘(ℝ,E × H) 𝓘(ℝ,E) ∞ (c.projection (F := F)) := by
  let := (𝒜).chartedSpace
  have h : ContMDiff 𝓘(ℝ,E × H) 𝓘(ℝ,E) ∞ (Prod.fst : X × F → X) := by
    rw [modelWithCornersSelf_prod]
    exact contMDiff_fst
  intro z
  obtain ⟨i,hi⟩ := (𝒜).covers z
  have hm := ((𝒜).piece i).open_source.mem_nhds hi
  apply ((h.comp_contMDiffOn ((𝒜).smooth_piece i)).contMDiffAt hm).congr_of_eventuallyEq
  filter_upwards [hm] with w hw
  exact ((c.localTrivialization i).coe_fst hw).symm

theorem projection_regular (z : c.TotalSpace (F := F)) : letI := (𝒜).chartedSpace
    Surjective (mfderiv 𝓘(ℝ,E × H) 𝓘(ℝ,E) c.projection z) := by
  let := (𝒜).chartedSpace
  let := (𝒜).isManifold
  obtain ⟨i,hi⟩ := (𝒜).covers z
  let x := c.projection z
  let v := (c.flatChart i z).2
  have hx : x ∈ c.U i := hi
  have he : c.localGraph i v x=z := by
    have h : (x,v)=c.flatChart i z := Prod.ext ((c.localTrivialization i).coe_fst hi).symm rfl
    exact (congrArg (c.flatChart i).symm h).trans ((c.flatChart i).left_inv hi)
  have hg : c.projection ∘ c.localGraph i v =ᶠ[𝓝 x] id := by
    filter_upwards [(c.isOpen_U i).mem_nhds hx] with y hy
    exact (c.localTrivialization i).proj_symm_apply' hy
  have hd := mfderiv_comp x ((c.smooth_projection E hc ha).mdifferentiable (by simp) _)
    (((c.localGraph_smooth E hc ha i v).contMDiffAt ((c.isOpen_U i).mem_nhds hx)).mdifferentiableAt
      (by simp))
  rw [hg.mfderiv_eq,mfderiv_id,he] at hd
  intro u
  exact ⟨_,(congrArg (fun L ↦ L u) hd).symm⟩

theorem ParallelValues.smooth (w : c.ParallelValues F) : letI := (𝒜).chartedSpace
    ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,E × H) ∞ w.graph := by
  let := (𝒜).chartedSpace
  intro x
  obtain ⟨i,hi⟩ := c.cover x
  apply ((c.localGraph_smooth E hc ha i (w.val i x)).contMDiffAt
    ((c.isOpen_U i).mem_nhds hi)).congr_of_eventuallyEq
  filter_upwards [(c.isOpen_U i).mem_nhds hi,w.eventually_val i hi] with y hy hy'
  rw [w.graph_eq i hy,hy']
  rfl

end ANNS.CousinData.Cocycle
