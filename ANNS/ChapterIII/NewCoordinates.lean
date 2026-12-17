module

public import ANNS.ChapterIII.UnderlyingSmooth
public import ANNS.ChapterIII.ChartDifferentials

/-! # ANNS III.2.6–7. Changing coordinates on a smaller neighbourhood -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {n m k : ℕ}

namespace Atlas

variable {A : Atlas X} {B : Atlas Y} {C : Atlas Z} {F : X → Y} {G : Y → Z}
    {x : X} {f g : X → ℂ}

variable {c : OpenPartialHomeomorph X (H n)} {φ : OpenPartialHomeomorph (H n) (H m)}

theorem Admits.post (hc : A.Admits ⟨n,c⟩) (hf : AnalyticOnNhd ℂ φ φ.source)
    (hg : AnalyticOnNhd ℂ φ.symm φ.target) :
    A.Admits ⟨m,c.trans φ⟩ := by
  intro x hx
  change x ∈ c.source ∩ c ⁻¹' φ.source at hx
  have hx' : c x ∈ φ.source := hx.2
  have hu : Chart.RegularAt ⟨n,c⟩ ⟨m,c.trans φ⟩ id x := by
    refine ⟨continuousAt_id,(hf _ hx').congr ?_⟩
    filter_upwards [c.open_target.mem_nhds (c.map_source hx.1)] with z hz
    exact congrArg φ (c.right_inv hz).symm
  have hv : Chart.RegularAt ⟨m,c.trans φ⟩ ⟨n,c⟩ id x := by
    refine ⟨continuousAt_id,(hg _ (φ.map_source hx')).congr ?_⟩
    filter_upwards [(φ.tendsto_symm hx').eventually
      (c.open_target.eventually_mem (c.map_source hx.1))] with z hz
    exact (c.right_inv hz).symm
  exact ⟨hu.comp (hc _ hx.1).1 (A.mem x) hx.1,
    (hc _ hx.1).2.comp hv hx hx.1⟩

theorem recenter {φ : OpenPartialHomeomorph (H m) (H n)}
    (hx : x ∈ c.source) {w : H m} (hw : w ∈ φ.source) (he : φ w = c x) :
    x ∈ (c.trans φ.symm).source ∧ (c.trans φ.symm) x = w ∧
    ((c.trans φ.symm).symm.trans c : H m → H n) =ᶠ[𝓝 w] φ := by
  refine ⟨⟨hx,show c x ∈ φ.target from he ▸ φ.map_source hw⟩,?_,?_⟩
  · change φ.symm (c x) = w
    rw [← he,φ.left_inv hw]
  · have ht : φ w ∈ c.target := he.symm ▸ c.map_source hx
    filter_upwards [(φ.continuousAt hw).eventually (c.open_target.eventually_mem ht)] with z hz
    exact c.right_inv hz

end Atlas

end ANNS.ChapterIII.ComplexGeometry
