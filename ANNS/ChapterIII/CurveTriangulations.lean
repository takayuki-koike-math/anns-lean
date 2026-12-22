module

public import ANNS.ChapterIII.CurveIdentification
public import ANNS.ChapterIII.SparseFrontiers
public import ANNS.ChapterIII.AnalyticNeighborhood

/-! # ANNS III.2.55 on complex spaces of dimension at most one

Neither compactness nor smoothness is assumed. Analytic subsets may
include entire components or meet infinitely many irreducible components.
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

open Dimension CWBridge

theorem triangulates_of_sparse_frontier [T2Space X] (h : Marked X)
    {S : Set X} {Z : Fin m → Set X}
    (hs : IsClosed S) (hf : Sparse (frontier S))
    (hz : ∀ j, IsClosed (Z j)) (hg : ∀ j, Sparse (frontier (Z j))) (he : ∀ j, Z j ⊆ S) :
    Triangulates S Z := by
  obtain ⟨ι,T,_,hm⟩ := h (fun _ => univ) (fun _ => univ_mem) _ (hf.union (sparse_iUnion hg))
  let := complex T
  exact ⟨complex T,inferInstance,structureOf T,
    compatible _ hs (adapted_marked T hs (fun z hz => hm z (Or.inl hz))) hz
      (fun j => adapted_marked T (hz j) (fun z hx => hm z (Or.inr (mem_iUnion.mpr ⟨j,hx⟩)))) he⟩

theorem complex_curve_triangulable (h : IsComplexSpace R)
    (hd : ∀ p, localDim R p ≤ 1) : Triangulable R.space :=
  (CurveTriangulation.marks h hd).1.fine.triangulable

/-- Simultaneous subcomplexes for a locally finite family. Each closed cell
is contained in some member of the prescribed neighborhood cover. -/
theorem complex_curve_subordinate (h : IsComplexSpace R) (hd : ∀ p, localDim R p ≤ 1)
    {J : Type} {B : J → Set R.space}
    (hb : ∀ j, AnalyticSubset R (B j)) (hl : LocallyFinite B)
    {V : R.space → Set R.space} (hv : ∀ x, V x ∈ 𝓝 x) :
    letI := h.hausdorff
    ∃ c : Topology.CWComplex (univ : Set R.space), letI := c
    ∃ T : Cells.Structure R.space,
      (∀ j, Adapted (B j)) ∧
      (∀ j, ChapterII.FaceNeighborhood.IsSubcomplex T.triangulation (B j)) ∧
      ∀ i, ∃ x, Cells.disk (X := R.space) i ⊆ V x := by
  let := h.hausdorff
  obtain ⟨ht,hf⟩ := CurveTriangulation.marks h hd
  apply ht.adapted (fun j => analytic_closed (hb j)) _ hv
  exact sparse_locally_finite_union
    (hl.subset fun j => (analytic_closed (hb j)).frontier_subset) (fun j => hf _ (hb j))

theorem ambient_triangulation_curves
    (h : IsComplexSpace R) (hd : ∀ p, localDim R p ≤ 1) (ha : AnalyticSubset R A)
    {Z : Fin m → Set R.space} (hz : ∀ j, AnalyticSubset R (Z j)) (he : ∀ j, Z j ⊆ A) :
    Triangulates A Z := by
  let := h.hausdorff
  obtain ⟨ht,hf⟩ := CurveTriangulation.marks h hd
  exact triangulates_of_sparse_frontier ht
    (analytic_closed ha) (hf _ ha) (fun j => analytic_closed (hz j)) (fun j => hf _ (hz j)) he

/-- The complete conclusion of III.2.55, with the original meaning of
analytic subsets of A. The ambient space may itself be singular. -/
theorem theorem_2_55_curves
    (h : IsComplexSpace R) (hd : ∀ p, localDim R p ≤ 1) (ha : AnalyticSubset R A)
    {B : Fin m → Set (vanishing R A).base}
    (hb : ∀ j, AnalyticSubset (vanishing R A).object (B j)) :
    Triangulates A (fun j => (vanishing R A).j '' B j) := by
  have hf := finite_vanishing h ha
  refine ambient_triangulation_curves h hd ha
    (fun j => IdealComparison.image_analytic _ (B j) hf (hb j)) ?_
  rintro j _ ⟨y,_,rfl⟩
  exact (support_vanishing ha).le y.property

/-- Direct replacement for III.2.55 on a smooth ambient curve. -/
theorem theorem_2_55_dimension_one
    (h : IsComplexManifold R) (hn : PureDim R 1) (ha : AnalyticSubset R A)
    {B : Fin m → Set (vanishing R A).base}
    (hb : ∀ j, AnalyticSubset (vanishing R A).object (B j)) :
    Triangulates A (fun j => (vanishing R A).j '' B j) := by
  refine theorem_2_55_curves (example_2_31_i h) ?_ ha hb
  intro p
  have he : h.chart.dimension p = 1 := ((pure_iff h.chart).mp hn) p
  rw [smooth (h.chart.at_dimension p),he,Nat.cast_one]

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry
