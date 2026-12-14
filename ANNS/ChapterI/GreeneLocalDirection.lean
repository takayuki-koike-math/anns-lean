module

public import ANNS.ChapterI.GreeneRestriction

/-! # The passage from uniform local approximation to separation of a tangent direction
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
open Module

open EllipticLocal CoordinatePDE

variable {n m : ℕ} {U K : Set (Chart n)} {A : Coefficients n 1 m}
variable {M : Type*} [TopologicalSpace M] {H : Submodule ℝ C(M,ℝ)} {k : ℕ}
variable {φ : Chart n → M}

theorem direction_on_compact {Z : Type*} [TopologicalSpace Z] [CompactSpace Z] [T2Space Z]
    [SecondCountableTopology Z] (q : C(Z,M)) {V : Set (Chart n)} {ψ : Chart n → Z}
    (ho : IsOpen V) (hv : V ⊆ U) (ha : SmoothCoefficients U A) (he : ∀ x ∈ U,EllipticAt A x)
    (h : ∀ f : H,Solves A U φ f.val) (hψ : ContinuousOn ψ V) (hq : ∀ y ∈ V,q (ψ y) = φ y)
    {x v : Chart n} (hx : x ∈ V) (g : C(Z,ℝ))
    (hg : g ∈ closure (range (restriction H q))) (hd : fderiv ℝ (g ∘ ψ) x v ≠ 0) :
    ∃ f : H,fderiv ℝ (f.val ∘ φ) x v ≠ 0 := by
  let L := restriction H q
  let G := L.range.topologicalClosure
  have hG : IsClosed (G : Set C(Z,ℝ)) := L.range.isClosed_topologicalClosure
  let : IsCompletelyMetrizableSpace G := hG.isCompletelyMetrizableSpace
  obtain ⟨D,hD⟩ := derivative_functional (H := G) ψ x v (fun f ↦
    ((closure_smooth q ho hv ha he h hψ hq f).contDiffAt (ho.mem_nhds hx)).differentiableAt (by simp))
  let r : H → G := fun f ↦ ⟨L f,L.range.le_topologicalClosure (LinearMap.mem_range_self L f)⟩
  have hdr : DenseRange r := by
    intro f
    rw [IsInducing.subtypeVal.closure_eq_preimage_closure_image,← range_comp]
    exact f.property
  obtain ⟨f,hf⟩ := hdr.exists_mem_open (isOpen_ne_fun D.continuous (continuous_const (y := (0 : ℝ))))
    ⟨⟨g,hg⟩,by change D ⟨g,hg⟩ ≠ 0; rw [hD]; exact hd⟩
  have hfg : (r f).val ∘ ψ =ᶠ[𝓝 x] f.val ∘ φ := by
    filter_upwards [ho.mem_nhds hx] with y hy
    exact congrArg f.val (hq y hy)
  change D (r f) ≠ 0 at hf
  rw [hD,hfg.fderiv_eq] at hf
  exact ⟨f,hf⟩

end ANNS.GreeneWu
