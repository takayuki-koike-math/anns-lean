module

public import ANNS.ChapterIII.LeafVelocity

/-! # ANNS III.2.10(ii). A smooth inverse on an open neighborhood of the leaf -/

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

variable [FiniteDimensional ℝ E]

theorem real_inverse {g : E → H m} {D : Set E} (hu : u ∈ D) (ho : IsOpen D)
    (hs : ∀ x ∈ D, ContDiffAt ℝ ∞ g x)
    (hi : Bijective (fderiv ℝ g u)) :
    ∃ s : OpenPartialHomeomorph E (H m),
      (s : E → H m) = g ∧ u ∈ s.source ∧ s.source ⊆ D ∧
      (∀ x ∈ s.source, Bijective (fderiv ℝ g x)) ∧
      (∀ z ∈ s.target, ContDiffAt ℝ ∞ s.symm z) := by
  let := FiniteDimensional.completeSpace ℝ E
  let T := (LinearEquiv.ofBijective (fderiv ℝ g u).toLinearMap hi).toContinuousLinearEquiv
  have ht : T.toContinuousLinearMap = fderiv ℝ g u := rfl
  have hc := hs u hu
  have hd : HasStrictFDerivAt g T.toContinuousLinearMap u :=
    hc.hasStrictFDerivAt (by rw [ht]; exact (hc.differentiableAt (by simp)).hasFDerivAt) (by simp)
  let e := hd.toOpenPartialHomeomorph g
  have he : (e : E → H m) = g := hd.toOpenPartialHomeomorph_coe
  have h₀ : u ∈ e.source := hd.mem_toOpenPartialHomeomorph_source
  have hi' : (fderiv ℝ g u).IsInvertible := ⟨T,ht⟩
  have hn := (hc.continuousAt_fderiv (by simp)).eventually hi'.eventually_nhds
  obtain ⟨V,hV,hv,hp⟩ := mem_nhds_iff.mp (hn.and (ho.eventually_mem hu))
  let s := e.restrOpen V hv
  have hs' : ∀ x ∈ s.source, (fderiv ℝ g x).IsInvertible ∧ x ∈ D := fun _ hx ↦ hV hx.2
  refine ⟨s,he,⟨h₀,hp⟩,fun _ hx ↦ (hs' _ hx).2,fun _ hx ↦ (hs' _ hx).1.bijective,?_⟩
  intro z hz
  obtain ⟨⟨d,hd⟩,hx⟩ := hs' _ (s.map_target hz)
  have hf : ContDiffAt ℝ ∞ s (s.symm z) := by
    rw [show (s : E → H m) = g from he]
    exact hs _ hx
  refine s.contDiffAt_symm (f₀' := d) hz ?_ hf
  rw [hd,← show (s : E → H m) = g from he]
  exact (hf.differentiableAt (by simp)).hasFDerivAt

end LeviLeaf


end ANNS.ChapterIII.ComplexGeometry
