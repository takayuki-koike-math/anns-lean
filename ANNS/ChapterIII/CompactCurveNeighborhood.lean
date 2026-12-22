module

public import ANNS.ChapterIII.CompactCurveTriangulation

/-! # ANNS III.2.56 for compact analytic curves in arbitrary complex spaces

All the conclusions of the remark concern the curve and its subsets.
We work intrinsically on the support. In higher ambient dimensions we
do not assert a triangulation of the ambient space.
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

open Dimension ChapterII.Transition.FlatClass.Extension

variable (h : IsComplexSpace R) (ha : AnalyticSubset R A) (hc : IsCompact A)
    (hd : ∀ p, localDim (vanishing R A).object p ≤ 1)

include h ha hc hd

/-- Intrinsic triangulation of the support of the compact analytic subset. -/
theorem compact_analytic_triangulable : Triangulable A := by
  let := isCompact_iff_compactSpace.mp hc
  let e : (vanishing R A).object.space ≃ₜ A := Homeomorph.setCongr (support_vanishing ha)
  let := e.symm.compactSpace
  exact CurveTriangulation.transport e
    (compact_complex_triangulable (Reduction.canonical h ha).2.1 hd)

/-- The subcomplex assertions on the curve itself for a simultaneous family.
The ambient type of this conclusion is the curve, not the larger space. -/
theorem intrinsic_triangulation_curve
    {B : Fin m → Set (vanishing R A).base}
    (hb : ∀ j, AnalyticSubset (vanishing R A).object (B j)) :
    Triangulates (univ : Set A) (fun j =>
      (Subtype.val : A → R.space) ⁻¹' ((vanishing R A).j '' B j)) := by
  let := h.hausdorff
  let := isCompact_iff_compactSpace.mp hc
  let e : (vanishing R A).object.space ≃ₜ A := Homeomorph.setCongr (support_vanishing ha)
  let := e.symm.compactSpace
  obtain ⟨ht,hf⟩ := CurveTriangulation.reduced (Reduction.canonical h ha).2.1
    (Reduction.canonical h ha).2.2.1 hd
  let Z (j : Fin m) := (Subtype.val : A → R.space) ⁻¹' ((vanishing R A).j '' B j)
  have hz (j : Fin m) : IsClosed (Z j) :=
    (analytic_closed (IdealComparison.image_analytic _ (B j) (finite_vanishing h ha) (hb j))).preimage
      continuous_subtypeVal
  refine triangulates_of_finite_frontier (CurveTriangulation.transport e ht)
    isClosed_univ (by simp) hz ?_ (fun _ => subset_univ _)
  intro j
  apply finite_frontier_of_preimage e.continuous e.surjective (hz j)
  have he : e ⁻¹' Z j = B j := by
    ext x
    change (vanishing R A).j x ∈ (vanishing R A).j '' B j ↔ x ∈ B j
    exact Subtype.val_injective.mem_set_image
  rw [he]
  exact hf _ (hb j)

/-- III.2.56, including strong retractions, extension with uniqueness and
finite generation of integral singular homology in every degree. -/
theorem remark_2_56_curve
    {B : Fin m → Set (vanishing R A).base}
    (hb : ∀ j, AnalyticSubset (vanishing R A).object (B j)) :
    Triangulable A ∧
    (∀ j, Neighborhoods ((Subtype.val : A → R.space) ⁻¹' ((vanishing R A).j '' B j))) ∧
    ∀ q, Module.Finite ℤ (ANNS.AlgebraicTopology.IntegralSingularHomology A q) := by
  obtain ⟨c,t,T,_,_,_,_,_,_,hs,_⟩ := intrinsic_triangulation_curve h ha hc hd hb
  let := isCompact_iff_compactSpace.mp hc
  exact ⟨⟨_,⟨T.triangulation⟩⟩,fun j _ hw =>
    example_3_117_cofinal (X := TopCat.of A) T.triangulation (hs j) hw,
    FiniteHomology.triangulated T.triangulation⟩

theorem compact_homology_low_dim (q : ℕ) :
    Module.Finite ℤ (ANNS.AlgebraicTopology.IntegralSingularHomology A q) := by
  let := isCompact_iff_compactSpace.mp hc
  obtain ⟨_,⟨T⟩⟩ := compact_analytic_triangulable h ha hc hd
  exact FiniteHomology.triangulated T q

theorem analytic_pair_low_dim {C : Set (vanishing R A).base}
    (hb : AnalyticSubset (vanishing R A).object C) :
    Neighborhoods ((Subtype.val : A → R.space) ⁻¹' ((vanishing R A).j '' C)) :=
  (remark_2_56_curve h ha hc hd (B := fun _ : Fin 1 => C) (fun _ => hb)).2.1 0

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry
