module

public import ANNS.ChapterIII.IrreducibleSpace
public import ANNS.ChapterIII.ReductionFunctor

/-! # ANNS III.2.39. Global irreducibility is independent of nilpotent structure -/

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

namespace AnalyticGeometry

open QuotientCoherence (germAt germAt_res)

variable {A B : Set R.space} {D : Opens (H n)}

open LocalCoordinates

namespace Branches

variable {P Q Z : SetGerm R x} {I J : Ideal (LocalRing R x)}

open Reduction

theorem image_total (R : LocRingSpC) (B : Set (object R).space) :
    topology R '' B = Set.univ ↔ B = Set.univ := by
  constructor
  · intro h
    apply Set.eq_univ_of_forall
    intro y
    obtain ⟨z,hz,he⟩ := h.ge (Set.mem_univ (topology R y))
    exact (topology R).injective he ▸ hz
  rintro rfl
  exact Set.image_univ_of_surjective (topology R).surjective

theorem global_reduction (h : IsComplexSpace R) :
    GloballyIrreducible R ↔ GloballyIrreducible (object R) := by
  constructor
  · intro e
    refine ⟨e.1.map (topology R).symm,?_⟩
    intro A B ha hb he
    have ha' := analytic_image h ha
    have hb' := analytic_image h hb
    rw [← image_total R] at he
    rw [Set.image_union] at he
    exact (e.2 _ _ ha' hb' he).imp (image_total R _).mp (image_total R _).mp
  intro e
  refine ⟨e.1.map (topology R),?_⟩
  intro A B ha hb he
  have a := (Reduction.analytic_iff h).mpr ha
  have b := (Reduction.analytic_iff h).mpr hb
  have hh : topology R ⁻¹' A ∪ topology R ⁻¹' B = Set.univ := by
    rw [← Set.preimage_union,he,Set.preimage_univ]
  have t (S : Set R.space) (ht : topology R ⁻¹' S = Set.univ) : S = Set.univ := by
    rw [← Set.image_preimage_eq S (topology R).surjective]
    exact (image_total R _).mpr ht
  exact (e.2 _ _ a b hh).imp (t A) (t B)

theorem one_point (p : R.space) (h : ∀ q : R.space, q = p) :
    GloballyIrreducible R := by
  refine ⟨⟨p⟩,?_⟩
  intro A B _ _ he
  exact (show p ∈ A ∨ p ∈ B from he.ge (Set.mem_univ _)).imp
    (fun hp ↦ Set.eq_univ_of_forall fun q ↦ (h q).symm ▸ hp)
    (fun hp ↦ Set.eq_univ_of_forall fun q ↦ (h q).symm ▸ hp)

end Branches

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
