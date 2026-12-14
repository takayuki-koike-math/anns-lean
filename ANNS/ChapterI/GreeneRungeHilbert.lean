module

public import ANNS.ChapterI.GreeneWeakPrimitive

/-! # Runge approximation modulo tests off a compact set, in L²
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
variable [MeasurableSpace M] [BorelSpace M] {μ : Measure M}

open scoped RealInnerProductSpace
variable {V D : Set M} {z u : Lp ℝ 2 μ}
variable [PreconnectedSpace M] [NoncompactSpace M]


omit [PreconnectedSpace M] [NoncompactSpace M] [MeasurableSpace M] [BorelSpace M] in
theorem lap_supported (hf : Test n univ f) (hz : tsupport (lap n f) ⊆ Kᶜ) :
    Test n Kᶜ (lap n f) := ⟨hf.laplacian.smooth,hf.laplacian.compact,hz⟩

theorem runge_orthogonal (hμ : IsRiemannianVolume n μ) (hc : IsCompact (closure V))
    (hk : IsCompact K) (hh : NoHoles K)
    (hf : Test n univ f) (hs : tsupport (lap n f) ⊆ Kᶜ)
    (hz : z ∈ (solutions n μ V)ᗮ) (hd : Supported n K (charge μ z)) : charge μ z f = 0 := by
  obtain ⟨u,hu,he⟩ := primitive hμ hc hz
  have hw : Weak n Kᶜ (charge μ u) := by
    intro g hg
    rw [he g (hg.mono (subset_univ _)),hd _ hg]
  rw [← he f hf]
  exact hw.improve hμ (charge_bounded hμ u _) hk hh hc hu _ (lap_supported hf hs)

/-- The correction on the right has support disjoint from K. Thus the error,
even though measured in global L², can be tested near K without it. -/
theorem runge_l2 (hμ : IsRiemannianVolume n μ) (hc : IsCompact (closure V))
    (hk : IsCompact K) (hh : NoHoles K) (hf : Test n univ f)
    (hs : tsupport (lap n f) ⊆ Kᶜ) (ε : ℝ) (hε : 0 < ε) :
    ∃ u ∈ solutions n μ V,∃ g,Test n Kᶜ g ∧ ‖ltwo μ f - (u + ltwo μ g)‖ < ε := by
  let S := solutions n μ V ⊔ (inclusion n μ Kᶜ).range
  have hx : ltwo μ f ∈ S.topologicalClosure := by
    rw [← Submodule.orthogonal_orthogonal_eq_closure,Submodule.mem_orthogonal]
    intro z hz
    have ha := (Submodule.mem_orthogonal' S _).mp hz
    have hv : z ∈ (solutions n μ V)ᗮ :=
      (Submodule.mem_orthogonal' _ _).mpr (fun _ hu ↦ ha _ (Submodule.mem_sup_left hu))
    have hd : Supported n K (charge μ z) := by
      intro g hg
      exact ha _ (Submodule.mem_sup_right ⟨⟨g,hg⟩,rfl⟩)
    exact runge_orthogonal hμ hc hk hh hf hs hv hd
  obtain ⟨v,hv,he⟩ := Metric.mem_closure_iff.mp
    (show ltwo μ f ∈ closure (S : Set (Lp ℝ 2 μ)) from hx) ε hε
  obtain ⟨u,hu,_,⟨g,rfl⟩,rfl⟩ := Submodule.mem_sup.mp hv
  rw [dist_eq_norm] at he
  exact ⟨u,hu,g.val,g.property,he⟩


end Beltrami

end ANNS.GreeneWu
