module

public import ANNS.ChapterIII.LeafGraph
public import ANNS.ChapterIII.LeafCauchyRiemann

/-! # ANNS III.2.10(ii). Holomorphic graphs for every admissible projection -/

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

theorem mini_exercise_2_10_ii [FiniteDimensional ℝ E]
    {f : E → H n} {P : H n →L[ℂ] H m} {M : Set (H n)} {D : Set E}
    (hu : u ∈ D) (ho : IsOpen D) (h : ∀ x ∈ D, HorizontalAt M f x)
    (hi : Bijective (fderiv ℝ (P ∘ f) u)) :
    ∃ s : OpenPartialHomeomorph E (H m),
      (s : E → H m) = P ∘ f ∧ u ∈ s.source ∧ s.source ⊆ D ∧
      (∀ x ∈ s.source, ContDiffAt ℝ ∞ s x) ∧
      (∀ z ∈ s.target, ContDiffAt ℝ ∞ s.symm z) ∧
      EqOn (P ∘ f ∘ s.symm) id s.target ∧
      (∀ z ∈ s.target, ∀ v, fderiv ℝ (f ∘ s.symm) z (I • v) =
        I • fderiv ℝ (f ∘ s.symm) z v) ∧ AnalyticOnNhd ℂ (f ∘ s.symm) s.target := by
  have hs : ∀ x ∈ D, ContDiffAt ℝ ∞ (P ∘ f) x :=
    fun x hx ↦ (P.restrictScalars ℝ).contDiff.contDiffAt.comp x (h _ hx).smooth
  obtain ⟨s,he,hp,hd,hb,hr⟩ := real_inverse hu ho hs hi
  have hj : ∀ z ∈ s.target, ∀ v, fderiv ℝ (f ∘ s.symm) z (I • v) =
      I • fderiv ℝ (f ∘ s.symm) z v := by
    intro z hz
    exact graph_J he hz (h _ (hd (s.map_target hz))) ((hr z hz).differentiableAt (by simp))
      (hb _ (s.map_target hz)).1
  refine ⟨s,he,hp,hd,?_,hr,formula_394 he,hj,analytic_of_J s.open_target ?_ hj⟩
  · intro x hx
    rw [he]
    exact hs x (hd hx)
  · exact fun z hz ↦ (h _ (hd (s.map_target hz))).smooth.comp z (hr z hz)

end LeviLeaf


end ANNS.ChapterIII.ComplexGeometry
