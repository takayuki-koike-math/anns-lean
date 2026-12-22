module

public import ANNS.ChapterIII.CurvePositiveReference
public import ANNS.ChapterIII.KodairaEmbeddingTheorem

/-! # ANNS v1.2, III.2.177. A proof via metrics and Kodaira embedding

A point divisor supplies the initial bundle of positive degree. The
curvature correction constructs its metric. This avoids splitting into
uniformization cases. The remaining steps use the unitary flat twist,
the root on the original line bundle, and III.2.136.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6400
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 260000

open CategoryTheory TopologicalSpace Opposite Set Filter
open scoped Topology Classical
namespace ANNS.ChapterIII.ComplexGeometry.CurveIntegration

open ANNS.ChapterII ANNS.ChapterII.Ringed
open HolBundle HolBundle.Presentation HolBundle.Presentation.Hodge
open AnalyticGeometry AnalyticGeometry.Potentials.FlatLines
open AnalyticGeometry.CurveIndex
attribute [local instance] CurveIndex.carrierCompact

variable {X : Type} [TopologicalSpace X] {A : Atlas X}

open KodairaEmbedding Principal
open ANNS.Projective
open scoped LinearAlgebra.Projectivization

variable [T2Space X] [SecondCountableTopology X] [CompactSpace X] [ConnectedSpace X]
    (b : A.Pure 1)

/-- The degree-one positive starting bundle can be chosen at any point. -/
theorem positive_point (x : X) :
    let P := CurveIndex.point A.manifold (A.pure_iff.mpr b) x
    let M := DivisorMetric.divisorBundle (Principal.single P)
    algebraicDegree b (Line.cl M) = 1 ∧ ∃ h : M.data.Metric, h.IsPositive := by
  let P := CurveIndex.point A.manifold (A.pure_iff.mpr b) x
  let M := DivisorMetric.divisorBundle (Principal.single P)
  have hM : algebraicDegree b (Line.cl M) = 1 :=
    (congrArg (algebraicDegree b) (lineOf_bundle A (Principal.single P)).symm).trans
      (value_one b P)
  exact ⟨hM,(positive_iff_degree_by_curvature b M).mpr (by rw [hM]; decide)⟩

omit [SecondCountableTopology X] in
theorem embedding_of_metric (L : HolBundle.Object A 1) (h : L.data.Metric) (hp : h.IsPositive) :
    ∃ n : ℕ, ∃ F : X → ℙ ℂ (ComplexTangent.H (n+1)),
      A.ProperEmbedding (ProjectiveAtlas.standard n) F := by
  obtain ⟨_,_,n,_,F,_,hf⟩ := (embedding_iff L).mp ⟨h,hp⟩
  cases n with
  | zero =>
    obtain ⟨x⟩ := (inferInstance : Nonempty X)
    exact (no_projective_zero (F x)).elim
  | succ n =>
    have e : A.Embedding (ProjectiveAtlas.standard n) F := hf
    exact ⟨n,F,e,e.embedding.continuous.isProperMap⟩

/-- Theorem III.2.177, with no prescribed projective dimension. -/
theorem projective_and_positive :
    (∃ n : ℕ, ∃ F : X → ℙ ℂ (ComplexTangent.H (n+1)),
      A.ProperEmbedding (ProjectiveAtlas.standard n) F) ∧
    ∀ L : HolBundle.Object A 1, (∃ h : L.data.Metric, h.IsPositive) ↔
      0 < algebraicDegree b (Line.cl L) := by
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  let P := CurveIndex.point A.manifold (A.pure_iff.mpr b) x
  let M := DivisorMetric.divisorBundle (Principal.single P)
  obtain ⟨_,g,hg⟩ := positive_point b x
  refine ⟨embedding_of_metric M g hg,fun L ↦ ?_⟩
  exact ⟨(positive_iff_degree_by_curvature b L).mp,positive_of_reference b L M g hg⟩

end ANNS.ChapterIII.ComplexGeometry.CurveIntegration
