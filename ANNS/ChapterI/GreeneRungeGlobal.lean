module

public import ANNS.ChapterI.GreeneRungeStep

/-! # Global harmonic Runge approximation for arbitrary smooth Riemannian metrics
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

variable [SecondCountableTopology M] [PreconnectedSpace M] [NoncompactSpace M]

/-- Uniform approximation by globally harmonic functions on a compact set
whose complement has no relatively compact open-and-closed component. -/
theorem runge (hk : IsCompact K) (hh : NoHoles K) (hf : Near n K f) (ε : ℝ) (hε : 0 < ε) :
    ∃ g : C(M,ℝ),Harmonic n univ g ∧ ∀ p ∈ K,|g p - f p| < ε := by
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (Chart n) M
  let : LocallyPathConnectedSpace M := ChartedSpace.locallyPathConnectedSpace (Chart n) M
  obtain ⟨D,h0,hm,hc,hd,hx⟩ := hh.exhaust hk
  obtain ⟨v,hv,he⟩ := hf.extend hk
  have hi : Near n (D 0) v := by rwa [h0]
  let P := fun i (g : C(M,ℝ)) ↦ Near n (D i) g
  let Q := fun (i : ℕ) (g u : C(M,ℝ)) ↦ ∀ x ∈ D i,|u x - g x| < ε/4 * (1/2:ℝ)^i
  obtain ⟨F,hF,hP,hQ⟩ := dependent_sequence (P := P) (Q := Q) hi
    (fun i g hg ↦ Near.step hg (hc i) (hd i) (hc (i+1)) (hm (Nat.le_succ _)) _ (by positivity))
  obtain ⟨g,hg,hg'⟩ := geometric_limit hm hx F hε hQ
  refine ⟨g,harmonic_limit hg ?_,?_⟩
  · intro p
    obtain ⟨i,hp⟩ := hx p
    refine ⟨interior (D i),isOpen_interior,mem_interior_iff_mem_nhds.mpr hp,?_⟩
    filter_upwards [eventually_ge_atTop i] with j hj
    obtain ⟨W,_,hs,h⟩ := hP j
    exact h.mono (interior_subset.trans ((hm hj).trans hs))
  · rw [h0,hF] at hg'
    intro p hp
    rw [← he hp]
    exact hg' p hp

variable (n M) in
theorem runge_kernel : (equation n M).kernel.Runge := by
  intro K hk hh f hf ε hε
  obtain ⟨g,hg,he⟩ := runge hk hh (kernel_near hf) ε hε
  exact ⟨⟨g,mem_kernel hg⟩,he⟩


end Beltrami

end ANNS.GreeneWu
