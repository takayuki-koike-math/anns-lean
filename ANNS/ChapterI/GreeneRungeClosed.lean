module

public import ANNS.ChapterI.GreeneRungeLimit

/-! # Harmonicity of a locally uniform limit on expanding domains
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
variable [IsContMDiffRiemannianBundle 𝓘(ℝ,Chart n) ∞ (Chart n) (fun p : M ↦ TangentSpace 𝓘(ℝ,Chart n) p)]
variable [SigmaCompactSpace M] [T2Space M]
    [IsContinuousRiemannianBundle (Chart n) (fun p : M ↦ TangentSpace 𝓘(ℝ,Chart n) p)]


variable [SecondCountableTopology M]

theorem harmonic_limit {F : ℕ → C(M,ℝ)} {g : C(M,ℝ)}
    (hg : Tendsto F atTop (𝓝 g))
    (he : ∀ p : M,∃ V,IsOpen V ∧ p ∈ V ∧ ∀ᶠ i in atTop,Harmonic n V (F i)) :
    Harmonic n univ g := by
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (Chart n) M
  apply harmonic_local
  intro p _
  obtain ⟨V,hv,hp,h⟩ := he p
  let P := equation n M
  have hs : window n p V ⊆ (chartAt (Chart n) p).target := inter_subset_left
  have ho := open_window (n := n) hv p
  have ha : SmoothCoefficients (window n p V) (P.op p) :=
    fun z i j ↦ (P.smooth p z i j).mono hs
  have hc := closed_solutions ho ha (fun _ hy ↦ P.elliptic p _ (hs hy))
    ((chartAt (Chart n) p).continuousOn_symm.mono hs)
  have hr : P.kernel.SolvesOn p (window n p V) (g ∘ (chartAt (Chart n) p).symm) :=
    hc.mem_of_tendsto hg (h.mono fun i hi ↦ hi.coordinates hv p)
  obtain ⟨h1,h2⟩ := (solves_iff ho hs).mp hr
  refine ⟨(chartAt (Chart n) p).source ∩ V,(chartAt (Chart n) p).open_source.inter hv,⟨mem_chart_source _ _,hp⟩,?_⟩
  rw [← image_window]
  exact of_chart ho hs h1 h2 (fun _ _ ↦ rfl)

omit [SecondCountableTopology M] in
theorem mem_kernel {g : C(M,ℝ)} (hg : Harmonic n univ g) :
    g ∈ (equation n M).solutions := by
  refine ((equation n M).kernel.criterion g).mpr fun a ↦ ?_
  have he := hg.coordinates isOpen_univ a
  rw [show window n a univ = (chartAt (Chart n) a).target by simp [window]] at he
  exact he

omit [SecondCountableTopology M] in
theorem harmonic_of_kernel {g : C(M,ℝ)} (hg : g ∈ (equation n M).solutions) :
    Harmonic n univ g := by
  have hs := ((equation n M).kernel.criterion g).mp hg
  apply harmonic_local
  intro p _
  have hx : p ∈ (chartAt (Chart n) p).source := mem_chart_source _ _
  obtain ⟨hf,hz⟩ := (solves_iff (chartAt (Chart n) p).open_target Subset.rfl).mp (hs p)
  exact ⟨_,(window_chart (chartAt (Chart n) p).open_target Subset.rfl).1,
    ⟨_,(chartAt (Chart n) p).map_source hx,(chartAt (Chart n) p).left_inv hx⟩,
    of_chart (chartAt (Chart n) p).open_target Subset.rfl hf hz (fun _ _ ↦ rfl)⟩


end Beltrami

end ANNS.GreeneWu
