module

public import ANNS.ChapterI.HodgeSystems

/-! # Link to the canonical multi-index operators and their symbols, including germs of locally smooth inputs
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

namespace System

variable {P : System n r s m} {Q : System n s q l} {v w : Chart n → Fiber r}


theorem realizes {P : System n r r m} (hU : IsOpen U) (h : P.Smooth U) :
    ∃ A : Coefficients n r m,SmoothCoefficients U A ∧
      (∀ v : Chart n → Fiber r,ContDiffOn ℝ ∞ v U → EqOn (applyOperator A v) (P.act v) U) ∧
      ∀ y ∈ U,∀ ξ v,symbol A y (realCovector ξ) v = P.principal y ξ v := by
  let S := fun y ξ ↦ Matrix.of (fun a b ↦ (P.part a b).principal y ξ)
  obtain ⟨A,ha,ht,hs⟩ := realize_entries (fun a b ↦ (P.part a b).act) S
    (fun a b ↦ Op.expression hU (h a b))
  refine ⟨A,ha,?_,?_⟩
  · intro v hv y hy
    obtain ⟨V,hV,h1,hv',L,he,hl⟩ :=
      smooth_window_extension hU (singleton_subset_iff.mpr hy) isCompact_singleton
    let w := fun b ↦ L (fun z ↦ v z b)
    have hw (b) : ContDiff ℝ ∞ (w b) := hl _ (contDiffOn_pi.mp hv b)
    have he' : EqOn v (fun z b ↦ w b z) V := fun _ hz ↦ funext fun b ↦ he (fun z ↦ v z b) hz
    have hy' := h1 (mem_singleton _)
    have he'' : applyOperator A v y = applyOperator A (fun z b ↦ w b z) y := by
      funext a
      apply Finset.sum_congr rfl
      intro z _
      exact Finset.sum_congr rfl fun b _ ↦ congrArg (A z y a b * ·)
        (diff_congr hV (he (fun z ↦ v z b)) (canonicalWord z.2) hy')
    exact he''.trans ((funext fun a ↦ ht w hw a hy).trans (P.locality hV he' hy').symm)
  · intro y hy ξ v
    rw [symbol,hs y hy ξ]
    rfl

end System

end ANNS.Hodge
