module

public import ANNS.ChapterI.ManifoldHomotopyCoordinates

/-! # Smooth manifold homotopies defined near the time cylinder

The domain is an arbitrary open neighborhood of [0,1] times the source
manifold. The induced Euclidean domain in each source chart and its
smoothness and cylinder containment are constructed, not supplied.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
open Set Function Bundle TopologicalSpace
open scoped ContDiff Manifold Topology

namespace ANNS.ManifoldHomotopy

variable {E M V N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [TopologicalSpace N] [ChartedSpace V N]

structure Data where
  domain : Opens (ℝ × N)
  map : ℝ × N → M
  smooth : ContMDiffOn (𝓘(ℝ,ℝ).prod 𝓘(ℝ,V)) 𝓘(ℝ,E) ∞ map domain
  cylinder : uIcc (0 : ℝ) 1 ×ˢ (univ : Set N) ⊆ domain

namespace Data

variable (H : Data (E := E) (M := M) (V := V) (N := N))

def localDomain (c : OpenPartialHomeomorph N V) : Opens (ℝ × V) :=
  ⟨(univ ×ˢ c.target) ∩ sourceLift c ⁻¹' (H.domain : Set (ℝ × N)),by
    exact ((OpenPartialHomeomorph.refl ℝ).prod c.symm).isOpen_inter_preimage H.domain.isOpen⟩

theorem local_smooth (c : OpenPartialHomeomorph N V)
    (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ,V) ∞ N) :
    ContMDiffOn 𝓘(ℝ,ℝ × V) 𝓘(ℝ,E) ∞ (H.map ∘ sourceLift c) (H.localDomain c) :=
  H.smooth.comp ((sourceLift_smooth c hc).mono inter_subset_left) (fun _ hz ↦ hz.2)

theorem local_cylinder (c : OpenPartialHomeomorph N V) :
    uIcc (0 : ℝ) 1 ×ˢ c.target ⊆ H.localDomain c := by
  intro z hz
  exact ⟨⟨mem_univ _,hz.2⟩,H.cylinder ⟨hz.1,mem_univ _⟩⟩

theorem smoothAt (t : ℝ) (ht : t ∈ uIcc (0 : ℝ) 1) (x : N) :
    ContMDiffAt (𝓘(ℝ,ℝ).prod 𝓘(ℝ,V)) 𝓘(ℝ,E) ∞ H.map (t,x) :=
  H.smooth.contMDiffAt (H.domain.isOpen.mem_nhds (H.cylinder ⟨ht,mem_univ x⟩))

theorem sliceSmooth (t : ℝ) (ht : t ∈ uIcc (0 : ℝ) 1) :
    ContMDiff 𝓘(ℝ,V) 𝓘(ℝ,E) ∞ (fun x ↦ H.map (t,x)) := by
  intro x
  exact (H.smoothAt t ht x).comp x (contMDiffAt_const.prodMk contMDiffAt_id)

end Data
end ANNS.ManifoldHomotopy
