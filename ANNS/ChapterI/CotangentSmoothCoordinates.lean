module

public import ANNS.ChapterI.ChartTangentMaps
public import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
public import Mathlib.Geometry.Manifold.VectorBundle.Hom

/-! # Smooth evaluation of genuine covectors in arbitrary smooth coordinates

The domain is mathlib's native continuous-linear-map bundle on the tangent
bundle. The inverse-chart tangent vector is produced by the actual tangent
map, and bundle evaluation proves smoothness of each coordinate component.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1200000
open Set Function Filter Topology Bundle
open scoped ContDiff Manifold

namespace ANNS.CotangentCoordinates

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

abbrev Model := E →L[ℝ] ℂ
abbrev Fiber (x : M) := TangentSpace 𝓘(ℝ,E) x →L[ℝ] ℂ
abbrev Space := TotalSpace (Model (E := E)) (Fiber (E := E) (M := M))

def coordinate (c : OpenPartialHomeomorph M E) (p : Space (E := E) (M := M)) : E →L[ℝ] ℂ :=
  p.snd.comp (ChartTangentMaps.inverseTangent c (c p.proj))

theorem coordinate_apply_contMDiffAt (c : OpenPartialHomeomorph M E)
    (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ,E) ∞ M)
    (v : E) (p : Space (E := E) (M := M)) (hp : p.proj ∈ c.source) :
    ContMDiffAt (𝓘(ℝ,E).prod 𝓘(ℝ,Model (E := E))) 𝓘(ℝ,ℂ) ∞
      (fun q : Space (E := E) (M := M) ↦ coordinate c q v) p := by
  let I := 𝓘(ℝ,E).prod 𝓘(ℝ,Model (E := E))
  have hbase : ContMDiffAt I 𝓘(ℝ,E) ∞
      (fun q : Space (E := E) (M := M) ↦ q.proj) p := Bundle.contMDiffAt_proj _
  have hchart := (contMDiffAt_of_mem_maximalAtlas hc hp).comp p hbase
  have hin : ContMDiffAt I (𝓘(ℝ,E).prod 𝓘(ℝ,E)) ∞
      (fun q : Space (E := E) (M := M) ↦ (⟨c q.proj,v⟩ : TangentBundle 𝓘(ℝ,E) E)) p := by
    apply Bundle.contMDiffAt_totalSpace_iff.mpr
    refine ⟨hchart,?_⟩
    simpa only [trivializationAt_model_space_apply] using
      (contMDiffAt_const : ContMDiffAt I 𝓘(ℝ,E) ∞ (fun _ : Space (E := E) (M := M) ↦ v) p)
  have ht := (contMDiffAt_symm_of_mem_maximalAtlas hc (c.map_source hp)).contMDiffAt_tangentMap
    (X := (⟨c p.proj,v⟩ : TangentBundle 𝓘(ℝ,E) E)) (m := ∞) (by simp)
  have hv : ContMDiffAt I (𝓘(ℝ,E).prod 𝓘(ℝ,E)) ∞
      (fun q : Space (E := E) (M := M) ↦
        (⟨q.proj,ChartTangentMaps.inverseTangent c (c q.proj) v⟩ : TangentBundle 𝓘(ℝ,E) M)) p := by
    apply (ht.comp p hin).congr_of_eventuallyEq
    filter_upwards [hbase.continuousAt.preimage_mem_nhds (c.open_source.mem_nhds hp)] with q hq
    change (⟨q.proj,_⟩ : TangentBundle 𝓘(ℝ,E) M)=⟨c.symm (c q.proj),_⟩
    rw [c.left_inv hq]
    rfl
  have hξ : ContMDiffAt I I ∞ (fun q : Space (E := E) (M := M) ↦
      (⟨q.proj,q.snd⟩ : Space (E := E) (M := M))) p := contMDiffAt_id
  have happ := hξ.clm_bundle_apply (F₁ := E) (E₁ := TangentSpace 𝓘(ℝ,E))
    (F₂ := ℂ) (E₂ := Trivial M ℂ) hv
  have hs := Bundle.contMDiffAt_totalSpace_iff.mp happ |>.2
  exact hs

end ANNS.CotangentCoordinates
