module

public import ANNS.ChapterIII.ReciprocalCharts
public import ANNS.ChapterIII.ComplexLineAtlas

/-! # ANNS III.2.23. The omitted point of a full affine chart has measure zero in the other chart -/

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

open ANNS.Projective Atlas
open scoped LinearAlgebra.Projectivization

namespace ProjectiveMetric

open ProjectiveAtlas FubiniStudy HolBundle
open scoped ComplexConjugate ComplexOrder Matrix

open MeasureTheory

theorem source_cover (i j : Fin 2) (hne : i ≠ j) (x : Space 1) :
    x ∈ (patch i).source ∨ x ∈ (patch j).source := by
  obtain ⟨k,hk⟩ := ProjectiveAtlas.cover (basis 1) x
  have hu : ∀ i j k : Fin 2, i ≠ j → k = i ∨ k = j := by decide
  rcases hu i j k hne with rfl|rfl
  · exact Or.inl hk
  · exact Or.inr hk

theorem omitted (i j : Fin 2) (hne : i ≠ j) :
    (patch i).sourceᶜ = {axis j} := by
  ext x
  constructor
  · intro hx
    have hj := (source_cover i j hne x).resolve_left hx
    have hz : patch j x = 0 := by
      funext k
      rw [Subsingleton.elim k 0]
      by_contra h
      exact hx ((patch j).left_inv hj ▸ (other_source j i hne.symm _).mpr h)
    show x = (patch j).symm 0
    rw [← hz,(patch j).left_inv hj]
  · rintro rfl h
    exact hne (axis_window j i h)

def affinePoint (i : Fin 2) (z : ℂ) := (patch i).symm (lineHomeo z)

theorem affine_chart (i : Fin 2) (z : ℂ) :
    patch i (affinePoint i z) = lineHomeo z :=
  (patch i).right_inv (mem_univ _)

theorem missed_null (i j : Fin 2) (hne : i ≠ j) :
    ∀ᵐ z : ℂ, affinePoint j z ∈ (patch i).source := by
  have h0 : ∀ᵐ z : ℂ, z ≠ 0 := by simp [ae_iff]
  filter_upwards [h0] with z hz
  exact (other_source j i hne.symm _).mpr hz

theorem other_point (i j : Fin 2) (hne : i ≠ j) {z : ℂ} (hz : z ≠ 0) :
    affinePoint j z = affinePoint i z⁻¹ := by
  have hs : affinePoint j z ∈ (patch i).source :=
    (other_source j i hne.symm _).mpr hz
  have he : patch i (affinePoint j z) = lineHomeo z⁻¹ :=
    congrFun (reciprocal j i hne.symm) (lineHomeo z)
  exact ((patch i).left_inv hs).symm.trans (congrArg (patch i).symm he)

end ProjectiveMetric

end ANNS.ChapterIII.ComplexGeometry
