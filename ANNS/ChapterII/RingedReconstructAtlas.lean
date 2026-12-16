module

public import ANNS.ChapterII.RingedReconstructTransitions

/-! # II.3.97. Recovering the smooth structure -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 200000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry

namespace ANNS.ChapterII.Ringed


open scoped Manifold ContDiff
open Topology Filter

namespace LocRingSpC
open LocallyRingedSpace.IsOpenImmersion
variable {X Y : LocRingSpC}

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]


def LocallyEuclidean.patches (h : X.LocallyEuclidean E) (p : X.space) :
    Patch X E p :=
  let t := (h p).choose_spec
  Patch.ofIso t.choose_spec.1 t.choose_spec.2.some

namespace Reconstruction
variable (a : ∀ p : X.space, Patch X E p)

@[instance_reducible] def charts : ChartedSpace E X.space where
  atlas := Set.range fun p ↦ (a p).chart
  chartAt p := (a p).chart
  mem_chart_source p := (a p).center_mem
  chart_mem_atlas p := ⟨p,rfl⟩



theorem manifold [FiniteDimensional ℝ E] :
    letI := charts a
    IsManifold 𝓘(ℝ,E) ∞ X.space := by
  let := charts a
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨p,rfl⟩ ⟨q,rfl⟩
  exact ((a p).transition (a q)).mono fun _ h ↦ h.1

theorem smooth_of_section {W : Opens X.space} {g : X.space → ℂ}
    (h : Represents (X := X) W g) (p : W) :
    letI := charts a
    ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,ℂ) ∞ g p.val := by
  let := charts a
  apply contMDiffAt_iff_source.mpr
  let c := a p.val
  have hc := c.center_mem
  exact (c.test h (c.chart.map_source hc)
    ((c.chart.left_inv hc).symm ▸ p.property)).contMDiffWithinAt

theorem smooth_patch [FiniteDimensional ℝ E] (p : X.space) :
    letI := charts a
    ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ (show (a p).V → X.space from fun x ↦ (a p).i.val.base x) := by
  let := charts a
  have := manifold a
  intro x
  have ht : x.val ∈ (a p).chart.target := by rw [(a p).target]; exact x.property
  have ht' : x.val ∈ (chartAt E p).target := ht
  have h := contMDiffAt_symm_of_mem_maximalAtlas
    (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ,E)) (n := ∞) p) ht'
  exact (contMDiffAt_subtype_iff (x := x) |>.mpr h).congr_of_eventuallyEq
    (Eventually.of_forall fun z ↦ ((a p).symm_chart z).symm)

end Reconstruction

end LocRingSpC
end ANNS.ChapterII.Ringed
