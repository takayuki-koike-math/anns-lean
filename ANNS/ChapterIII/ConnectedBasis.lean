module

public import ANNS.ChapterIII.GermOrder

/-! # ANNS III.2.44. A neighbourhood basis with a specified connected dense part -/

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
open Coherence ANNS.ChapterII.SheafModules

variable {R T : LocRingSpC} {x : R.space} {U V W : Opens R.space} {n m k : ℕ}

namespace AnalyticGeometry

open QuotientCoherence (germAt germAt_res)

variable {A B : Set R.space} {D : Opens (H n)}

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {E F G : Set X} {L M : Set Y} {p : X} {f : X → Y}

def ConnectedBasis (E : Set X) (p : X) (G : Set X) : Prop :=
  ∀ N ∈ 𝓝 p, ∃ U C : Set X, IsOpen U ∧ p ∈ U ∧ U ⊆ N ∧
    IsConnected C ∧ C ⊆ E ∩ U ∧ E ∩ U ⊆ closure C ∧ C ⊆ G

namespace ConnectedBasis

theorem mono (h : ConnectedBasis E p F) (he : ∀ᶠ y in 𝓝 p, y ∈ E → y ∈ F → y ∈ G) :
    ConnectedBasis E p G := by
  intro N hN
  obtain ⟨U,C,ho,hp,hu,hc,hsub,hd,hF⟩ := h _ (inter_mem hN he)
  exact ⟨U,C,ho,hp,fun _ hz ↦ (hu hz).1,hc,hsub,hd,
    fun _ hz ↦ (hu (hsub hz).2).2 (hsub hz).1 (hF hz)⟩

theorem pull (hf : Topology.IsEmbedding f) (h : ConnectedBasis (f '' E) (f p) L)
    (hg : ∀ z ∈ E, f z ∈ L → z ∈ G) : ConnectedBasis E p G := by
  intro N hN
  rw [hf.isInducing.nhds_eq_comap] at hN
  obtain ⟨W,hW,hsub⟩ := mem_comap.mp hN
  obtain ⟨U,C,ho,hp,hu,hc,he,hd,_h⟩ := h _ hW
  have eq : f '' (f ⁻¹' C) = C := image_preimage_eq_of_subset
    (fun _ hz ↦ image_subset_range _ _ (he hz).1)
  rw [← eq] at hc
  have hconn := And.intro (image_nonempty.mp hc.nonempty)
    (hf.isInducing.isPreconnected_image.mp hc.isPreconnected)
  have hE {z : X} (hz : f z ∈ C) : z ∈ E := by
    obtain ⟨w,hw,hh⟩ := (he hz).1
    exact hf.injective hh ▸ hw
  refine ⟨f ⁻¹' U,f ⁻¹' C,ho.preimage hf.continuous,hp,fun _ hz ↦ hsub (hu hz),hconn,
    fun _ hz ↦ ⟨hE hz,(he hz).2⟩,?_,fun z hz ↦ hg z (hE hz) (_h hz)⟩
  rw [hf.closure_eq_preimage_closure_image,eq]
  exact fun z hz ↦ hd ⟨⟨z,hz.1,rfl⟩,hz.2⟩

theorem push (hf : Topology.IsOpenEmbedding f) (h : ConnectedBasis (f ⁻¹' L) p E)
    (hg : ∀ z, f z ∈ L → z ∈ E → f z ∈ M) : ConnectedBasis L (f p) M := by
  intro N hN
  obtain ⟨U,C,ho,hp,hu,hc,he,hd,hE⟩ := h _ (hf.continuous.continuousAt hN)
  refine ⟨f '' U,f '' C,hf.isOpenMap _ ho,⟨p,hp,rfl⟩,image_subset_iff.mpr hu,
    hc.image _ hf.continuous.continuousOn,?_,?_,?_⟩
  · rintro _ ⟨z,hz,rfl⟩
    exact ⟨(he hz).1,z,(he hz).2,rfl⟩
  · rintro _ ⟨hz,z,hu',rfl⟩
    exact image_closure_subset_closure_image hf.continuous ⟨z,hd ⟨hz,hu'⟩,rfl⟩
  rintro _ ⟨z,hz,rfl⟩
  exact hg z (he hz).1 (hE hz)

end ConnectedBasis

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
