module

public import ANNS.ChapterIII.RegularSingularDrop
public import Mathlib.Topology.MetricSpace.HausdorffDimension

/-! # ANNS III.2.96. Hausdorff dimension of a holomorphic image of a manifold of bounded local dimension. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2270000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.RegularIntegration

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5400
open ANNS.ChapterIII ComplexGeometry
open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical
open Coherence ANNS.ChapterII.SheafModules
open ComplexGeometry.AnalyticGeometry
open LocalCoordinates
open ComplexGeometry.AnalyticGeometry.Integration
open Reduction Modification Resolution Dimension LocRingSpC
attribute [local instance] OpenLift.incl_open
open scoped ENat
variable {R T : LocRingSpC} {x : R.space} {U V W : Opens R.space} {n m k p q : ℕ}
    {A B : Set R.space} {D : Opens (H n)}
open scoped ENNReal NNReal
open MeasureTheory MeasureTheory.Measure Metric
variable (h : IsComplexManifold R) (a : h.chart.atlas.Pure n) (q : R.space)
    {S : LocRingSpC} (f : T ⟶ R)

/-- Image in ambient coordinates. The source need not have pure dimension. -/
def visible (G : T.space → R.space) (E : Set T.space) : Set (H n) :=
  (a.coord q) '' (G '' E ∩ (a.coord q).source)

theorem visible_dim (g : IsComplexManifold T) (x : T.space) :
    dimH (visible h a q (T := T) f.val.base (g.chart.atlas.chart x).e.source) ≤
      ↑(g.chart.dimension x * 2) := by
  let e := g.chart.atlas.chart x
  let M := (a.coord q).source
  let V := e.e.target ∩ (f.val.base ∘ e.e.symm) ⁻¹' M
  let F := a.coord q ∘ f.val.base ∘ e.e.symm
  have hd : DifferentiableOn ℂ F V := by
    intro z hz
    exact (Atlas.coord_analytic (g.chart.atlas.admits_chart x) (a.admitted q)
      (Modeled.hol_base g.chart h.chart f) z hz.1 hz.2).differentiableAt.differentiableWithinAt
  have hs : visible h a q (T := T) f.val.base e.e.source ⊆ F '' V := by
    rintro _ ⟨_,⟨⟨y,hy,rfl⟩,hq⟩,rfl⟩
    refine ⟨e.e y,⟨e.e.map_source hy,?_⟩,?_⟩
    · change f.val.base (e.e.symm (e.e y)) ∈ M
      rwa [e.e.left_inv hy]
    simp only [F,Function.comp_apply,e.e.left_inv hy]
  apply ((dimH_mono hs).trans hd.dimH_image_le).trans
  apply (dimH_mono (subset_univ V)).trans
  rw [Real.dimH_univ_eq_finrank,← Module.finrank_mul_finrank ℝ ℂ,Complex.finrank_real_complex]
  simp only [H,Module.finrank_pi,Fintype.card_fin]
  exact le_of_eq (congrArg (Nat.cast : ℕ → ℝ≥0∞) (mul_comm 2 e.dim))

theorem smooth_image_dim (g : IsComplexManifold T) (hd : ∀ x, localDim T x ≤ p) :
    dimH (visible h a q (T := T) f.val.base univ) ≤ ↑(p*2) := by
  let := g.countable
  let U := fun x => (g.chart.atlas.chart x).e.source
  obtain ⟨s,hs,he⟩ := isOpen_iUnion_countable U
    (fun x => (g.chart.atlas.chart x).e.open_source)
  let V := fun x => visible h a q (T := T) f.val.base (U x)
  have hc : visible h a q (T := T) f.val.base univ ⊆ ⋃ x ∈ s, V x := by
    rintro _ ⟨_,⟨⟨y,_,rfl⟩,hq⟩,rfl⟩
    have hy : y ∈ ⋃ x ∈ s, U x := he.ge (mem_iUnion.mpr ⟨y,g.chart.atlas.mem y⟩)
    obtain ⟨x,hx,hyx⟩ := mem_iUnion₂.mp hy
    exact mem_iUnion₂.mpr ⟨x,hx,_,⟨⟨y,hyx,rfl⟩,hq⟩,rfl⟩
  apply (dimH_mono hc).trans
  rw [dimH_bUnion hs V]
  refine iSup₂_le fun x _ => (visible_dim h a q f g x).trans ?_
  have hx : g.chart.dimension x ≤ p :=
    Nat.cast_le.mp ((local_modeled g.chart x).symm.le.trans (hd x))
  exact Nat.cast_le.mpr (Nat.mul_le_mul_right 2 hx)

end ANNS.ChapterIII.RegularIntegration
