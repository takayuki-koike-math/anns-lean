module

public import ANNS.ChapterIII.CurveFrontier
public import ANNS.ChapterIII.FrontierCells
public import ANNS.ChapterIII.AnalyticNeighborhood

/-! # ANNS III.2.55–56 for a compact smooth ambient curve

These statements use no input on real-analytic triangulation. They retain
the ambient CW structure, compatible analytic subsets, and all the
subcomplex conclusions of the original statements.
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

theorem triangulates_of_finite_frontier [T2Space X] (h : Triangulable X)
    {S : Set X} {Z : Fin m → Set X}
    (hs : IsClosed S) (hf : (frontier S).Finite)
    (hz : ∀ j, IsClosed (Z j)) (hg : ∀ j, (frontier (Z j)).Finite) (he : ∀ j, Z j ⊆ S) :
    Triangulates S Z := by
  obtain ⟨c,⟨T⟩,ha,hb⟩ := adapted_family h hs hf hz hg
  exact ⟨c,inferInstance,T,compatible T hs ha hz hb he⟩

variable [CompactSpace R.space]

theorem ambient_triangulation_curve
    (h : IsComplexManifold R) (hn : PureDim R 1) (ha : AnalyticSubset R A)
    {Z : Fin m → Set R.space} (hz : ∀ j, AnalyticSubset R (Z j)) (he : ∀ j, Z j ⊆ A) :
    Triangulates A Z := by
  let := h.hausdorff
  have b := (pure_iff h.chart).mp hn
  exact triangulates_of_finite_frontier (SmoothTriangulation.triangulate b)
    (analytic_closed ha) (SmoothTriangulation.finite_frontier h b ha)
    (fun j => analytic_closed (hz j)) (fun j => SmoothTriangulation.finite_frontier h b (hz j)) he

/-- III.2.55, including the empty analytic subset and components of the ambient curve. -/
theorem theorem_2_55_curve
    (h : IsComplexManifold R) (hn : PureDim R 1) (ha : AnalyticSubset R A)
    {B : Fin m → Set (vanishing R A).base}
    (hb : ∀ j, AnalyticSubset (vanishing R A).object (B j)) :
    Triangulates A (fun j => (vanishing R A).j '' B j) := by
  have hf := finite_vanishing (example_2_31_i h) ha
  refine ambient_triangulation_curve h hn ha
    (fun j => IdealComparison.image_analytic _ (B j) hf (hb j)) ?_
  rintro j _ ⟨y,_,rfl⟩
  exact (support_vanishing ha).le y.property

theorem compact_homology_curve
    (h : IsComplexManifold R) (hn : PureDim R 1) (ha : AnalyticSubset R A)
    (q : ℕ) : Module.Finite ℤ (ANNS.AlgebraicTopology.IntegralSingularHomology A q) :=
  (remark_2_56 (ambient_triangulation_curve h hn ha (Z := fun _ : Fin 0 => A)
    (fun _ => ha) (fun _ => Subset.rfl))).2.2 (analytic_closed ha).isCompact q

theorem analytic_pair_curve
    (h : IsComplexManifold R) (hn : PureDim R 1) (ha : AnalyticSubset R A)
    {C : Set (vanishing R A).base}
    (hb : AnalyticSubset (vanishing R A).object C) :
    Neighborhoods ((Subtype.val : A → R.space) ⁻¹' ((vanishing R A).j '' C)) :=
  (remark_2_56 (theorem_2_55_curve h hn ha (B := fun _ : Fin 1 => C)
    (fun _ => hb))).2.1 0

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry
