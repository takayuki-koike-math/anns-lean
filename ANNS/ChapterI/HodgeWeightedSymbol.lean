module

public import ANNS.ChapterI.HodgeInducedPair

/-! # ANNS I.8.60 — the geometric codifferential has negative insertion as its symbol
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Topology MeasureTheory
open scoped ContDiff

namespace ANNS.Hodge
open EllipticLocal CoordinatePDE SmoothFields SmoothPartials

open scoped ComplexConjugate
variable {n r s q m l : ℕ} {U K : Set (Chart n)} {x : Chart n}

open ConnectionForms ExteriorSymbol
variable {p : ℕ}


theorem gramPair_ext {D : Block r} (hD : Injective (packMatrix r D)) {u v : Fiber r}
    (h : ∀ w,gramPair D u w = gramPair D v w) : u = v := by
  apply hD
  funext a
  have he := h (Pi.single a 1)
  apply (starRingEnd ℂ).injective
  simpa [gramPair,Pi.single_apply] using he

theorem negative_contraction {D : Chart n → Block (rank n r p)}
    (hD : FrameWeight U D) {H : Chart n → Block (rank n r (p+1))}
    (hx : x ∈ U) (Y : Potential n r) (θ : Chart n →L[ℝ] ℝ) (b : Frame n)
    (e : Gauge r) (ρ : ℂ)
    (h₀ : ∀ u v,gramPair (D x) u v = ρ * formPair b e u v)
    (h₁ : ∀ u v,gramPair (H x) u v = ρ * formPair b e u v)
    (u : Column n r (p+1)) :
    ((connectionMatrix p Y).dagger D H).principal x (tuple θ) u =
      -(contractMatrix r p (dualVector b θ) u) := by
  apply gramPair_ext (hD.injective _ hx)
  intro v
  rw [System.dagger_symbol _ hD H hx,connectionMatrix_principal,h₁,formPair_wedge,← h₀]
  simp [gramPair,Finset.sum_neg_distrib]

end ANNS.Hodge
