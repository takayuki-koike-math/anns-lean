module

public import ANNS.ChapterIII.UedaComparison

/-! # ANNS III.2.204. Uniform estimate for unitary flat cocycles with the integral quotient distance -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.UedaEstimate.Cech

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6200
open ANNS.ChapterII OrderedCech OrderedCech.Comparison OrderedCech.TopologicalComparison
open Set Function
open scoped Topology
attribute [local instance] OrderedCech.has_ext
variable {X : TopCat.{0}} {I J G H : Type} [AddCommGroup G] [AddCommGroup H]
variable {U : I → Opens X} {V : J → Opens X}
attribute [local instance] realModule
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

variable [CompactSpace X] [T2Space X] [ConnectedSpace X] (A : ComplexGeometry.Atlas X)
variable {φ : Class X ℝ →ₗ[ℝ] E} {D : ℝ}

/-- The cover, scalar coordinates and inter-component distance are fixed before
the flat cocycle or the choice of primitive. -/
theorem euclidean (hu : iSup U = ⊤) (hD : Larger φ D) :
    ∃ K : ℝ, 0 < K ∧ ∀ (a : Edges U Torus) (ha : Closed a) (f : I → X → ℂ),
      Hol A U f → BddAbove (sizes (doubles U) (delta (transition a) f)) →
      BddAbove (sizes U f) ∧ quotientLength φ D (classOf hu a ha) * supNorm U f ≤
        K * supNorm (doubles U) (delta (transition a) f) := by
  have hc : ∀ x, ∃ i, x ∈ U i := fun x => Opens.mem_iSup.mp (by rw [hu]; trivial)
  obtain ⟨Q⟩ := refinement A U hc
  obtain ⟨L,hL,p⟩ := Q.scaled_gauge
  obtain ⟨K,hK,q⟩ := compare_refinement A Q hu hD
  refine ⟨K * L,mul_pos hK hL,?_⟩
  intro a ha f hf h
  obtain ⟨hb,C,d,e⟩ := p _ _ _ (unitary a) hf (norm_nonneg' h) (residual_sup h)
  refine ⟨hb,?_⟩
  calc
    _ ≤ K * C * supNorm U f := mul_le_mul_of_nonneg_right (q a ha C d) (norm_nonneg' hb)
    _ = K * (C * supNorm U f) := mul_assoc _ _ _
    _ ≤ K * (L * supNorm (doubles U) (delta (transition a) f)) :=
      mul_le_mul_of_nonneg_left e hK.le
    _ = _ := (mul_assoc _ _ _).symm

end ANNS.ChapterIII.UedaEstimate.Cech
