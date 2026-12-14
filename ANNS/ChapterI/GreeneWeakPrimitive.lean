module

public import ANNS.ChapterI.GreeneChargeSupport

/-! # A compactly supported weak primitive for an orthogonal vector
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


theorem primitive (hμ : IsRiemannianVolume n μ) (hc : IsCompact (closure V))
    (hz : z ∈ (solutions n μ V)ᗮ) :
    ∃ u : Lp ℝ 2 μ,Supported n (closure V) (charge μ u) ∧
      ∀ f,Test n univ f → charge μ u (lap n f) = charge μ z f := by
  obtain ⟨C,_,hC⟩ := lap_estimate hμ hc
  have h : ∀ g : tests n V,‖inclusion n μ V g‖ ≤ C * ‖applyLap n μ V g‖ := fun g ↦
    hC g.val ((show Test n V g.val from g.property).mono subset_closure)
  obtain ⟨G,hG⟩ := test_inverse h
  rw [solutions,Submodule.orthogonal_orthogonal_eq_closure] at hz
  have he : z ∈ closure ((applyLap n μ V).range : Set (Lp ℝ 2 μ)) := hz
  refine ⟨G z,?_,?_⟩
  · intro f hf
    have hclosed : IsClosed {v | inner ℝ (G v) (ltwo μ f) = 0} :=
      isClosed_eq (G.continuous.inner continuous_const) continuous_const
    refine closure_minimal ?_ hclosed he
    rintro _ ⟨g,rfl⟩
    have hg : Test n V g.val := g.property
    change inner ℝ (G (applyLap n μ V g)) (ltwo μ f) = 0
    rw [hG]
    change inner ℝ (ltwo μ g.val) (ltwo μ f) = 0
    rw [inner_ltwo (hg.mem hμ) (hf.mem hμ)]
    have h0 (p) : g.val p * f p = 0 := by
      by_cases hp : p ∈ tsupport g.val
      · have hx : p ∉ tsupport f := fun e ↦ hf.support e (subset_closure (hg.support hp))
        simp [image_eq_zero_of_notMem_tsupport hx]
      · simp [image_eq_zero_of_notMem_tsupport hp]
    simp [h0]
  · intro f hf
    have hclosed : IsClosed {v | inner ℝ (G v) (ltwo μ (lap n f)) = inner ℝ v (ltwo μ f)} :=
      isClosed_eq (G.continuous.inner continuous_const) (continuous_id.inner continuous_const)
    refine closure_minimal ?_ hclosed he
    rintro _ ⟨g,rfl⟩
    have hg : Test n V g.val := g.property
    change inner ℝ (G (applyLap n μ V g)) _ = _
    rw [hG]
    change inner ℝ (ltwo μ g.val) (ltwo μ (lap n f)) = inner ℝ (ltwo μ (lap n g.val)) (ltwo μ f)
    rw [inner_ltwo (hg.mem hμ) (hf.laplacian.mem hμ),
      inner_ltwo (hg.laplacian.mem hμ) (hf.mem hμ),swap hμ (hg.mono (subset_univ V)) hf]


end Beltrami

end ANNS.GreeneWu
