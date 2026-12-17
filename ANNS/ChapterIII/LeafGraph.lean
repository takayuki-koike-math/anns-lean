module

public import ANNS.ChapterIII.LeafRealInverse

/-! # ANNS III.2.10(ii), Appendix (394). The inverse differential on the horizontal plane -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {n m k : ℕ}

namespace LeviLeaf

open Function Complex Hypersurface OneOne Defining

variable {L E : Type} [TopologicalSpace L] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : Atlas X} {ι : L → X} {u : E} {p q : L}

variable {f : E → H n} {M : Set (H n)} {s : OpenPartialHomeomorph E (H m)}
    {P : H n →L[ℂ] H m} {z : H m}

omit [NormedSpace ℝ E] in
theorem formula_394 (he : (s : E → H m) = P ∘ f) :
    EqOn (P ∘ f ∘ s.symm) id s.target := by
  intro z hz
  exact (congrFun he.symm (s.symm z)).trans (s.right_inv hz)

theorem inverse_differential (he : (s : E → H m) = P ∘ f)
    (hz : z ∈ s.target) (hd : DifferentiableAt ℝ f (s.symm z))
    (hs : DifferentiableAt ℝ s.symm z) :
    LeftInverse (fderiv ℝ (P ∘ f) (s.symm z)) (fderiv ℝ s.symm z) := by
  have hl : (P ∘ f) ∘ s.symm =ᶠ[𝓝 z] id :=
    (s.open_target.eventually_mem hz).mono fun _ h ↦ formula_394 he h
  have hc := (P.restrictScalars ℝ).differentiableAt.comp (s.symm z) hd
  have h' := (show DifferentiableAt ℝ (P ∘ f) (s.symm z) from hc).hasFDerivAt.comp z
    hs.hasFDerivAt
  have he' := h'.fderiv
  rw [hl.fderiv_eq,fderiv_id] at he'
  exact fun v ↦ DFunLike.congr_fun he'.symm v

theorem graph_J (he : (s : E → H m) = P ∘ f) (hz : z ∈ s.target)
    (h : HorizontalAt M f (s.symm z)) (hs : DifferentiableAt ℝ s.symm z)
    (hi : Injective (fderiv ℝ (P ∘ f) (s.symm z))) (v : H m) :
    fderiv ℝ (f ∘ s.symm) z (I • v) = I • fderiv ℝ (f ∘ s.symm) z v := by
  let R := fderiv ℝ s.symm z
  have hl := inverse_differential he hz h.diff hs
  obtain ⟨w,hw⟩ := h.rotated (R v)
  have h₁ : fderiv ℝ (P ∘ f) (s.symm z) w = I • v := by
    have ht := hl v
    rw [projected h.diff] at ht ⊢
    change P (fderiv ℝ f (s.symm z) w) = I • v
    rw [hw,map_smul]
    exact congrArg (I • ·) ht
  have h₂ : R (I • v) = w := hi ((hl _).trans h₁.symm)
  rw [fderiv_comp _ h.diff hs]
  change fderiv ℝ f (s.symm z) (R (I • v)) = I • fderiv ℝ f (s.symm z) (R v)
  rw [h₂,hw]

end LeviLeaf


end ANNS.ChapterIII.ComplexGeometry
