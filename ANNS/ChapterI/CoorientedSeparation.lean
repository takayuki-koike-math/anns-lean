module

public import ANNS.ChapterI.ManifoldSeparation
public import ANNS.ChapterI.CoorientedSides

/-! # I.8.56. Separation from local coorientation, without a tubular neighborhood -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
open Set Function TopologicalSpace

open scoped ContDiff Manifold
set_option synthInstance.maxHeartbeats 400000
namespace ANNS.Hypersurface

open NativeIdentityCanonical NativeOpenFlat

variable (E : Type*) {M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] [SigmaCompactSpace M]


include E in
theorem Coorientation.separation [ConnectedSpace M] {Y : Set M} (C : Coorientation Y)
    (hy : IsClosed Y) (hc : IsConnected Y) :
    (IsConnected Yᶜ ∨ Nat.card (ConnectedComponents ↥(Yᶜ))=2) ∧
    (FirstBettiZero M → Nat.card (ConnectedComponents ↥(Yᶜ))=2) := by
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace E M
  obtain ⟨V,vo,vy,hv,ht⟩ := C.neighborhood hy hc
  let U' : Opens M := ⟨Yᶜ,hy.isOpen_compl⟩
  let V' : Opens M := ⟨V,vo⟩
  have he : U' ⊔ V'=⊤ := top_unique (fun x _ ↦ or_iff_not_imp_left.mpr fun hx ↦
    vy (not_not.mp (show ¬ x ∉ Y from hx)))
  exact Hypersurface.separation E U' V' he hv ht

end ANNS.Hypersurface
