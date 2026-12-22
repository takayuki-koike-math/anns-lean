module

public import ANNS.ChapterIII.NadelKrull
public import ANNS.ChapterIII.NadelHull
public import ANNS.ChapterIII.CompareIdeals
public import ANNS.ChapterIII.ManifoldLocalRings

/-! # ANNS III.2.134. The passage from arbitrary jet order to coherence -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry
open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed Filter Set MeasureTheory
open Coherence ANNS.ChapterII.SheafModules
open scoped Topology Classical ENNReal

namespace DefiningIdeal

variable {R : LocRingSpC} {ι : Type} (J : DefiningIdeal R)
    (s : ι → Sections R.space ⊤)

/-- Finite-order interpolation suffices, without a choice of compatible interpolants. -/
theorem eq_of_jets (h : IsComplexManifold R) (hs : ∀ i, s i ∈ J.onOpen ⊤)
    (hj : ∀ (x : R.space) (z : LocalRing R x), z ∈ J.atPoint x → ∀ d : ℕ,
      ∃ i, z - R.space.presheaf.germ ⊤ x trivial (s i) ∈
        IsLocalRing.maximalIdeal (LocalRing R x) ^ (d+1)) :
    J = familyHull (R := R) s := by
  apply ext_stalk
  intro x
  let := ((corollary_2_5 h).2 x).1
  refine le_antisymm ?_ (familyHull_le s J hs x)
  intro z hz
  apply Multiplier.of_all_jets
  intro d
  obtain ⟨i,hi⟩ := hj x z hz d
  exact ⟨_,(familyHull (R := R) s).germ_mem trivial (familyHull_mem (R := R) s i),hi⟩

theorem coherent_of_jets (h : IsComplexManifold R) (hs : ∀ i, s i ∈ J.onOpen ⊤)
    (hj : ∀ (x : R.space) (z : LocalRing R x), z ∈ J.atPoint x → ∀ d : ℕ,
      ∃ i, z - R.space.presheaf.germ ⊤ x trivial (s i) ∈
        IsLocalRing.maximalIdeal (LocalRing R x) ^ (d+1)) :
    J.IsCoherent := by
  rw [J.eq_of_jets s h hs hj]
  exact familyHull_coherent s (example_2_31_i h)

end DefiningIdeal

end ANNS.ChapterIII.ComplexGeometry
