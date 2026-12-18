module

public import ANNS.ChapterIII.ConeFibres

/-! # ANNS III.2.68. Properness and openness of the quotient by the simultaneous sign involution -/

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
open Coherence ANNS.ChapterII.SheafModules

variable {R T : LocRingSpC} {x : R.space} {U V W : Opens R.space} {n m k : ℕ}

namespace QuadraticCone

open Atlas AnalyticGeometry AnalyticGeometry.Dimension AnalyticGeometry.Fractions
open AnalyticGeometry.LocalEquation
open QuotientCoherence (germAt)
open scoped nonZeroDivisors ENat

theorem continuous_point : Continuous point := continuous_subtypeVal

theorem continuous_pi : Continuous π := coverMap.val.base.hom.continuous

theorem proper : IsProperMap π := by
  let := space.hausdorff
  let f : X.space → H 2 := fun p ↦ ![point p 0,point p 1]
  have hf : Continuous f := by
    apply continuous_pi_iff.mpr
    intro i
    fin_cases i
    · change Continuous (fun p : X.space ↦ point p 0)
      exact (continuous_apply (0 : Fin 3)).comp continuous_point
    · change Continuous (fun p : X.space ↦ point p 1)
      exact (continuous_apply (1 : Fin 3)).comp continuous_point
  apply isProperMap_of_comp_of_t2 continuous_pi hf
  have he : (f ∘ π) = (fun w : H 2 ↦ fun i ↦ Ramification.Square.sq (w i)) := by
    funext w i
    unfold f
    rw [Function.comp_apply,point_pi]
    fin_cases i <;> rfl
  rw [he]
  exact IsProperMap.pi_map (X := fun _ : Fin 2 ↦ ℂ) (Y := fun _ ↦ ℂ)
    (f := fun _ ↦ Ramification.Square.sq) (fun _ ↦ Ramification.Square.proper)

theorem finite : Ramification.FiniteMap coverMap := by
  refine ⟨proper,fun p ↦ ?_⟩
  obtain ⟨w,rfl⟩ := onto p
  change (π ⁻¹' {π w}).Finite
  rw [fibre]
  exact (Set.finite_singleton _).insert _

theorem opens : IsOpenMap π := by
  intro S hs
  have he : π ⁻¹' (π '' S) = S ∪ (fun w : H 2 ↦ -w) ⁻¹' S := by
    ext w
    constructor
    · rintro ⟨v,hv,h⟩
      rcases pi_eq.mp h with rfl|rfl
      · exact Or.inl hv
      · exact Or.inr hv
    · rintro (hw|hw)
      · exact ⟨_,hw,rfl⟩
      exact ⟨-w,hw,symmetry w⟩
  apply (proper.isClosedMap.isQuotientMap continuous_pi onto).isOpen_preimage.mp
  rw [he]
  exact hs.union (hs.preimage continuous_neg)

end QuadraticCone

end ANNS.ChapterIII.ComplexGeometry
