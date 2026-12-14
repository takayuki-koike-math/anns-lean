module

public import ANNS.ChapterI.GreeneManifoldTests

/-! # Extension by zero in both directions between tests on open subsets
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


section
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {G : Y → ℝ}

/-- Extension by zero along a partial homeomorphism, linear even on arbitrary functions. -/
def transport (e : OpenPartialHomeomorph X Y) : (Y → ℝ) →ₗ[ℝ] (X → ℝ) where
  toFun g := e.source.indicator (g ∘ e)
  map_add' f g := by
    funext x
    by_cases hx : x ∈ e.source <;> simp [hx]
  map_smul' r f := by
    funext x
    by_cases hx : x ∈ e.source <;> simp [hx]

theorem transport_apply {e : OpenPartialHomeomorph X Y} {x : X} (hx : x ∈ e.source) :
    transport e G x = G (e x) := indicator_of_mem hx _

theorem transport_outside {e : OpenPartialHomeomorph X Y} {x : X} (hx : x ∉ e.source) :
    transport e G x = 0 := indicator_of_notMem hx _

theorem transport_germ {e : OpenPartialHomeomorph X Y} {x : X} (hx : x ∈ e.source) :
    transport e G =ᶠ[𝓝 x] G ∘ e :=
  (e.open_source.eventually_mem hx).mono fun _ hy ↦ transport_apply hy

theorem transport_id {e : OpenPartialHomeomorph X Y} (hs : tsupport G ⊆ e.target) :
    transport e.symm (transport e G) = G := by
  funext y
  by_cases hy : y ∈ e.target
  · rw [transport_apply (e := e.symm) hy,transport_apply (e.map_target hy),e.right_inv hy]
  · rw [transport_outside (e := e.symm) hy,image_eq_zero_of_notMem_tsupport (fun h ↦ hy (hs h))]

theorem transport_support [T2Space X] {e : OpenPartialHomeomorph X Y} {D : Set Y}
    (hd : IsCompact D) (hs : D ⊆ e.target) (hg : tsupport G ⊆ D) :
    tsupport (transport e G) ⊆ e.symm '' D := by
  refine closure_minimal ?_ (hd.image_of_continuousOn (e.continuousOn_symm.mono hs)).isClosed
  intro x hx
  by_cases hm : x ∈ e.source
  · exact ⟨e x,hg (subset_tsupport G (fun h ↦ hx ((transport_apply hm).trans h))),e.left_inv hm⟩
  · exact (hx (transport_outside hm)).elim

theorem transport_compact [T2Space X] {e : OpenPartialHomeomorph X Y}
    (hg : HasCompactSupport G) (hs : tsupport G ⊆ e.target) :
    HasCompactSupport (transport e G) ∧ tsupport (transport e G) ⊆ e.source := by
  have hu := transport_support (e := e) hg hs Subset.rfl
  exact ⟨(hg.image_of_continuousOn (e.continuousOn_symm.mono hs)).of_isClosed_subset
    (isClosed_tsupport _) hu,hu.trans (image_subset_iff.mpr (fun _ hy ↦ e.map_target (hs hy)))⟩
end

variable (n) in
def window (a : M) (U : Set M) := (chartAt (Chart n) a).target ∩ (chartAt (Chart n) a).symm ⁻¹' U

omit [IsManifold 𝓘(ℝ,Chart n) ∞ M] in
theorem open_window (ho : IsOpen U) (a : M) : IsOpen (window n a U) :=
  (chartAt (Chart n) a).symm.isOpen_inter_preimage ho

theorem chart_smooth (hf : ContMDiffOn 𝓘(ℝ,Chart n) 𝓘(ℝ) ∞ f U) (a : M) :
    ContDiffOn ℝ ∞ (f ∘ (chartAt (Chart n) a).symm) (window n a U) :=
  contMDiffOn_iff_contDiffOn.mp (hf.comp
    ((contMDiffOn_symm_of_mem_maximalAtlas (chart_mem_maximalAtlas a)).mono inter_subset_left)
    (fun _ hy ↦ hy.2))

theorem chart_smooth_on (hf : ContMDiff 𝓘(ℝ,Chart n) 𝓘(ℝ) ∞ f) (a : M) :
    ContDiffOn ℝ ∞ (f ∘ (chartAt (Chart n) a).symm) (chartAt (Chart n) a).target :=
  contMDiffOn_iff_contDiffOn.mp (hf.comp_contMDiffOn
    (contMDiffOn_symm_of_mem_maximalAtlas (chart_mem_maximalAtlas a)))


end Beltrami

end ANNS.GreeneWu
