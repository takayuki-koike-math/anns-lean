module

public import Oka.NormalizeProper

/-! Local compactness, countable compact covering, and simultaneous shrinking over a point. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Normalize
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {p x y : X} {U D : Opens X} {f g : X → ℂ}
variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
variable [NormedAddCommGroup W] [NormedSpace ℂ W]
variable {Z : Set V} {T : Set W} {u : X → V} {v : V → X}
variable {I : Type} [Fintype I]
variable {z w : Branch A}

instance branchLC [T2Space X] [LocallyCompactSpace X] : LocallyCompactSpace (Branch A) := by
  have : WeaklyLocallyCompactSpace (Branch A) := by
    constructor
    intro w
    obtain ⟨K,hk,i⟩ := exists_compact_mem_nhds w.base
    exact ⟨_,(proper A).isCompact_preimage hk,((continuous_base A).tendsto w) i⟩
  infer_instance

instance branchSigma [SigmaCompactSpace X] : SigmaCompactSpace (Branch A) := by
  refine ⟨fun n => Branch.base ⁻¹' compactCovering X n,
    fun n => (proper A).isCompact_preimage (isCompact_compactCovering X n),?_⟩
  rw [← preimage_iUnion,iUnion_compactCovering,preimage_univ]

/-- Shrink simultaneously at all branches over one point. -/
theorem shrink {s : Set (Branch A)} (hs : IsOpen s)
    (e : ∀ w, w.base = p → w ∈ s) :
    ∀ᶠ x in 𝓝 p, ∀ w, w.base = x → w ∈ s := by
  have h := (proper A).isClosedMap _ hs.isClosed_compl
  have i : p ∈ (Branch.base '' sᶜ)ᶜ := by
    rintro ⟨w,hw,rfl⟩
    exact hw (e w rfl)
  filter_upwards [h.isOpen_compl.mem_nhds i] with y hy w hw
  exact by_contra fun t => hy ⟨w,t,hw⟩
end Oka.Grauert.Normalize
