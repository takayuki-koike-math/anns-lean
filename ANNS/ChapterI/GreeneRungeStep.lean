module

public import ANNS.ChapterI.GreeneRungeSequence

/-! # Harmonic approximation on one compact set with a larger prescribed domain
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


variable (n) in
def Near (K : Set M) (f : M → ℝ) := ∃ U,IsOpen U ∧ K ⊆ U ∧ Harmonic n U f

variable [SigmaCompactSpace M] [T2Space M]

theorem Near.extend (h : Near n K f) (hk : IsCompact K) :
    ∃ g : C(M,ℝ),Near n K g ∧ EqOn g f K := by
  obtain ⟨U,ho,hs,hf⟩ := h
  obtain ⟨v,hv,he⟩ := Beltrami.extend hk ho hs hf.1
  let W := U ∩ interior {x | v x = f x}
  have hw : IsOpen W := ho.inter isOpen_interior
  have hW : K ⊆ W := fun _ hx ↦ ⟨hs hx,mem_interior_iff_mem_nhds.mpr (he _ hx)⟩
  refine ⟨⟨v,hv.smooth.continuous⟩,⟨W,hw,hW,?_⟩,fun _ hx ↦ (he _ hx).eq_of_nhds⟩
  exact (hf.mono inter_subset_left).congr hw (fun _ hx ↦ interior_subset hx.2)

variable [IsContMDiffRiemannianBundle 𝓘(ℝ,Chart n) ∞ (Chart n) (fun p : M ↦ TangentSpace 𝓘(ℝ,Chart n) p)]
variable [IsContinuousRiemannianBundle (Chart n) (fun p : M ↦ TangentSpace 𝓘(ℝ,Chart n) p)]
    [SecondCountableTopology M] [PreconnectedSpace M] [NoncompactSpace M]

theorem Near.step (h : Near n K f) (hk : IsCompact K) (hh : NoHoles K)
    (hd : IsCompact U) (hs : K ⊆ U) (ε : ℝ) (hε : 0 < ε) :
    ∃ v : C(M,ℝ),Near n U v ∧ ∀ p ∈ K,|v p - f p| < ε := by
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (Chart n) M
  let : LocallyPathConnectedSpace M := ChartedSpace.locallyPathConnectedSpace (Chart n) M
  let := borel M
  let : BorelSpace M := ⟨rfl⟩
  obtain ⟨μ,hμ⟩ := volume_exists n M
  obtain ⟨W,hw,hs',hf⟩ := h
  obtain ⟨D,hD,hh',hi,ht⟩ := hh.thicken hk hw hs'
  obtain ⟨B,hb,hb',_⟩ := exists_compact_between hd isOpen_univ (subset_univ _)
  have hc := hb.of_isClosed_subset isClosed_closure (closure_minimal interior_subset hb.isClosed)
  obtain ⟨v,hv,he⟩ := runge_window hμ hw hf hD hh' ht hk hi isOpen_interior hc
    (hs.trans hb') ε hε
  obtain ⟨g,hg,he'⟩ := Near.extend (show Near n U v from ⟨_,isOpen_interior,hb',hv⟩) hd
  exact ⟨g,hg,fun p hp ↦ by rw [he' (hs hp)]; exact he p hp⟩


end Beltrami

end ANNS.GreeneWu
