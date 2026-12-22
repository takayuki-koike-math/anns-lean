module

public import ANNS.ChapterIII.CurveModification
public import ANNS.ChapterIII.DimensionReduction

/-! # ANNS III.2.55 for compact complex spaces of dimension at most one

Normalization separates the branches. We triangulate its smooth source
and descend by a finite identification. Passing to the reduction does not
change the underlying topology. The statements allow singularities,
nilpotents, disconnected spaces and isolated points.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open Set Function Filter
open scoped Topology Classical Manifold ContDiff
namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent
open SimplicialStars Triangulations

variable {R : LocRingSpC} {A : Set R.space} {m : ℕ}
    {X : Type} [TopologicalSpace X]

open Dimension

namespace CurveTriangulation

theorem transport {Y : Type} [TopologicalSpace Y] (e : X ≃ₜ Y)
    (h : Triangulable X) : Triangulable Y := by
  obtain ⟨ι,⟨T⟩⟩ := h
  exact ⟨ι,⟨T.complex,e.symm.trans T.homeomorph,T.locallyFinite⟩⟩

theorem compact [CompactSpace R.space] (h : IsComplexSpace R)
    (hd : ∀ p, localDim R p ≤ 1) :
    Triangulable R.space ∧ ∀ B, AnalyticSubset R B → (frontier B).Finite := by
  let := h.hausdorff
  let e := Reduction.topology R
  let : CompactSpace (Reduction.object R).space := e.symm.compactSpace
  obtain ⟨ht,hf⟩ := reduced (Reduction.complex h) (Reduction.reduced R)
    (fun p => by rw [reduction_local]; exact hd _)
  exact ⟨transport e ht,fun B hb =>
    finite_frontier_of_preimage e.continuous e.surjective (analytic_closed hb)
      (hf _ (analytic_preimage hb (Reduction.inclusion R)))⟩

end CurveTriangulation

/-- The entire ambient space may itself be a singular compact curve. -/
theorem compact_complex_triangulable [CompactSpace R.space] (h : IsComplexSpace R)
    (hd : ∀ p, localDim R p ≤ 1) : Triangulable R.space :=
  (CurveTriangulation.compact h hd).1

theorem ambient_triangulation_low_dim [CompactSpace R.space]
    (h : IsComplexSpace R) (hd : ∀ p, localDim R p ≤ 1) (ha : AnalyticSubset R A)
    {Z : Fin m → Set R.space} (hz : ∀ j, AnalyticSubset R (Z j)) (he : ∀ j, Z j ⊆ A) :
    Triangulates A Z := by
  let := h.hausdorff
  obtain ⟨ht,hf⟩ := CurveTriangulation.compact h hd
  exact triangulates_of_finite_frontier ht
    (analytic_closed ha) (hf _ ha) (fun j => analytic_closed (hz j)) (fun j => hf _ (hz j)) he

/-- Full ambient conclusion of III.2.55 in dimension at most one. -/
theorem theorem_2_55_low_dim [CompactSpace R.space]
    (h : IsComplexSpace R) (hd : ∀ p, localDim R p ≤ 1) (ha : AnalyticSubset R A)
    {B : Fin m → Set (vanishing R A).base}
    (hb : ∀ j, AnalyticSubset (vanishing R A).object (B j)) :
    Triangulates A (fun j => (vanishing R A).j '' B j) := by
  have hf := finite_vanishing h ha
  refine ambient_triangulation_low_dim h hd ha
    (fun j => IdealComparison.image_analytic _ (B j) hf (hb j)) ?_
  rintro j _ ⟨y,_,rfl⟩
  exact (support_vanishing ha).le y.property

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry
