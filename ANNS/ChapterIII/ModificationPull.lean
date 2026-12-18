module

public import ANNS.ChapterIII.ProperModification
public import ANNS.ChapterIII.DivisorPullDense

/-! # ANNS III.2.70. Stalk isomorphisms on the complement and existence of every total transform on a smooth source. -/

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

namespace Modification

open LocRingSpC

attribute [local instance] OpenLift.incl_open

variable {S L : LocRingSpC} {φ : T ⟶ R} {ψ : S ⟶ T}

open Cartier Cartier.Pullback

theorem Away.stalk (h : Away φ A) {y : T.space} (hy : φ.val.base y ∉ A) :
    Function.Bijective (sharp φ y) := by
  obtain ⟨L,i,hi,he,h⟩ := h
  obtain ⟨p,rfl⟩ := he.ge (show y ∈ φ.val.base ⁻¹' Aᶜ from hy)
  have hc : Function.Bijective (sharp (i ≫ φ) p) := (openStalk _ _).bijective
  rw [sharp_comp] at hc
  constructor
  · intro a b e
    exact hc.1 (congrArg (sharp i p) e)
  intro t
  obtain ⟨z,hz⟩ := hc.2 (sharp i p t)
  exact ⟨z,(openStalk i p).injective hz⟩

theorem Away.injective (h : Away φ A) {y z : T.space} (hy : φ.val.base y ∉ A)
    (he : φ.val.base y = φ.val.base z) : y = z := by
  have hz : φ.val.base z ∉ A := he ▸ hy
  obtain ⟨L,i,hi,e,h⟩ := h
  obtain ⟨p,rfl⟩ := e.ge (show y ∈ φ.val.base ⁻¹' Aᶜ from hy)
  obtain ⟨q,rfl⟩ := e.ge (show z ∈ φ.val.base ⁻¹' Aᶜ from hz)
  exact congrArg i.val.base (h.base_open.injective (show (i ≫ φ).val.base p =
    (i ≫ φ).val.base q from he))

theorem Over.full (h : Over φ A) (k : IsComplexManifold T) : Full φ :=
  full_of_dense h.target k (h.dense.mono (fun _ hy ↦ (h.away.stalk hy).1))

theorem ProperModification.full (h : ProperModification φ) (k : IsComplexManifold T) :
    Full φ :=
  h.choose_spec.full k

theorem all_divisors (h : ProperModification φ) (k : IsComplexManifold T) (D : Divisor R) :
    CanPull φ D := (h.full k).all D

end Modification

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
