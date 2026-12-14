module

public import ANNS.ChapterI.EllipticTestOn
public import ANNS.ChapterI.EllipticDifferenceExtension

/-! # A smooth coordinate column agrees locally with a global compactly supported section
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

namespace ANNS.SmoothBundle.CoordinateCover
open ANNS.SmoothFields ANNS.SmoothPartials ANNS.EllipticLocal CoordinatePDE

variable {n r : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Fin n → ℝ) M]
    {B : M → Type*} [∀ x,AddCommGroup (B x)] [∀ x,Module ℂ (B x)]
    [∀ x,TopologicalSpace (B x)] [TopologicalSpace (TotalSpace (Fin r → ℂ) B)]
    [FiberBundle (Fin r → ℂ) B] [VectorBundle ℂ (Fin r → ℂ) B]
    (C : CoordinateCover (E := Fin n → ℝ) (r := r) B)
variable [∀ x,Module ℝ (B x)] [VectorBundle ℝ (Fin r → ℂ) B]
    [ContMDiffVectorBundle ∞ (Fin r → ℂ) B 𝓘(ℝ,Fin n → ℝ)]

variable [T2Space M]

theorem extend_germ (j : C.Index) (v : Chart n → Fiber r)
    (hv : ContDiffOn ℝ ∞ v (C.chart j).target)
    {x : M} (hx : x ∈ (C.chart j).source) :
    ∃ (s : C.compatible) (V : Set M),IsOpen V ∧ x ∈ V ∧ V ⊆ (C.chart j).source ∧
      ∀ p ∈ V,C.coordinateValue s j (C.chart j p) = v (C.chart j p) := by
  have hy := (C.chart j).map_source hx
  have hU := (C.chart j).open_target
  obtain ⟨W,hW,hxW,hWU,T,he,hs⟩ :=
    smooth_window_extension hU (singleton_subset_iff.mpr hy) isCompact_singleton
  obtain ⟨c,hc,hk,ht,hc1⟩ := cutoff_window hU (singleton_subset_iff.mpr hy) isCompact_singleton
  let f := fun y a ↦ T (fun z ↦ v z a) y
  have hf : ContDiff ℝ ∞ f := contDiff_pi.mpr fun i ↦ hs _ (contDiffOn_pi.mp hv i)
  let s := C.localizedTest j (fun y ↦ c y • f y) (hc.smul hf) hk.smul_right
    ((tsupport_smul_subset_left _ _).trans ht)
  let O := W ∩ interior {y | c y = 1}
  have ho : IsOpen O := hW.inter isOpen_interior
  refine ⟨s.val,_,(C.chart j).isOpen_inter_preimage ho,⟨hx,hxW (mem_singleton _),
    hc1 (mem_singleton _)⟩,inter_subset_left,?_⟩
  intro p hp
  have ht' : C.chart j p ∈ O := hp.2
  unfold s
  rw [C.localizedTest_coordinate _ _ _ _ _ (hWU ht'.1),
    show c (C.chart j p) = 1 from interior_subset ht'.2,one_smul]
  exact funext fun a ↦ (he (fun z ↦ v z a) ht'.1).symm

end ANNS.SmoothBundle.CoordinateCover
