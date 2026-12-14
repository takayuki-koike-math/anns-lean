module

public import ANNS.ChapterI.GreeneHarmonicGerm

/-! # Locality of the harmonicity predicate
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Topology Bundle TopologicalSpace MeasureTheory
open scoped ContDiff Manifold

namespace ANNS.GreeneWu
open EllipticLocal CoordinatePDE

namespace Beltrami
open RiemannianDensity ChartTangentMaps SmoothBundle.CoordinateCover IsManifold
open scoped Bundle
variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Chart n) M]
    [IsManifold 𝓘(ℝ,Chart n) ∞ M]
variable {a p : M} {U K : Set M} {f g : M → ℝ} {y : Chart n}
variable [RiemannianBundle (fun p : M ↦ TangentSpace 𝓘(ℝ,Chart n) p)]
theorem harmonic_local (h : ∀ p ∈ U,∃ V,IsOpen V ∧ p ∈ V ∧ Harmonic n V f) :
    Harmonic n U f := by
  constructor
  · intro p hp
    obtain ⟨V,hv,hp',hf⟩ := h p hp
    exact (hf.1.contMDiffAt (hv.mem_nhds hp')).contMDiffWithinAt
  · intro p hp
    obtain ⟨V,_,hp',hf⟩ := h p hp
    exact hf.2 hp'

theorem Harmonic.congr (h : Harmonic n U f) (ho : IsOpen U)
    (he : EqOn g f U) : Harmonic n U g := by
  refine ⟨h.1.congr he,fun p hp ↦ ?_⟩
  rw [lap_congr n (he.eventuallyEq_of_mem (ho.mem_nhds hp)),h.2 hp]

theorem harmonic_const (r : ℝ) : Harmonic n U (fun _ ↦ r) :=
  ⟨contMDiffOn_const,by rw [lap_const]; exact fun _ _ ↦ rfl⟩

variable [IsContMDiffRiemannianBundle 𝓘(ℝ,Chart n) ∞ (Chart n) (fun p : M ↦ TangentSpace 𝓘(ℝ,Chart n) p)]
variable [SigmaCompactSpace M] [T2Space M]
    [IsContinuousRiemannianBundle (Chart n) (fun p : M ↦ TangentSpace 𝓘(ℝ,Chart n) p)]

theorem kernel_germ (h : (equation n M).kernel.Germ f p) :
    ∃ U,IsOpen U ∧ p ∈ U ∧ Harmonic n U f := by
  rcases h with ⟨r,hr⟩ | ⟨a,hp,V,hv,hp',hs,u,hu,he⟩
  · obtain ⟨V,hs,hv,hp⟩ := mem_nhds_iff.mp hr
    exact ⟨V,hv,hp,(harmonic_const r).congr hv (fun _ hy ↦ hs hy)⟩
  · obtain ⟨hf,hz⟩ := (solves_iff hv hs).mp hu
    exact ⟨_,(window_chart hv hs).1,⟨_,hp',(chartAt (Chart n) a).left_inv hp⟩,
      of_chart hv hs hf hz (fun _ hy ↦ he _ hy)⟩

theorem kernel_near (h : ∀ p ∈ K,(equation n M).kernel.Germ f p) :
    ∃ U,IsOpen U ∧ K ⊆ U ∧ Harmonic n U f := by
  let V := {p | ∃ U,IsOpen U ∧ p ∈ U ∧ Harmonic n U f}
  refine ⟨V,isOpen_iff_mem_nhds.mpr ?_,fun p hp ↦ kernel_germ (h p hp),
    harmonic_local (fun _ hp ↦ hp)⟩
  rintro p ⟨U,ho,hp,hf⟩
  exact mem_of_superset (ho.mem_nhds hp) fun _ hq ↦ ⟨U,ho,hq,hf⟩


end Beltrami

end ANNS.GreeneWu
