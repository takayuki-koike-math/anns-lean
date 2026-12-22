module

public import ANNS.ChapterIII.CurveSystemIntegrals

/-! # ANNS v1.2 p.516. Positive degree, complete linear systems and projective equations -/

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

open ComplexTangent Atlas HolBundle HolBundle.Presentation
open Bidegree Bidegree.WithFrame Bidegree.WithFrame.Connection
open Plurisubharmonic Plurisubharmonic.Strict
open KodairaEmbedding KodairaEmbedding.RootForms KodairaEmbedding.MetricTransfer
open HolBundle.Presentation.Hodge
open scoped ContDiff

variable {X : Type} [TopologicalSpace X] {A : Atlas X}
    (K L : HolBundle.Object A 1) {x : X} {m n : ℕ}


open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed
open ProjectiveAtlas ProjectiveMetric ProjectiveMetric.QuotientLine
open AnalyticGeometry HolBundle.Presentation.Hodge
open ANNS.Projective CurveReference WeierstrassPlane
open AnalyticGeometry.CurveIndex AnalyticGeometry.Potentials.FlatLines
open scoped LinearAlgebra.Projectivization

open ANNS.ChapterII ANNS.ChapterII.Ringed
open AnalyticGeometry AnalyticGeometry.Potentials.FlatLines
open AnalyticGeometry.CurveIndex
attribute [local instance] CurveIndex.carrierCompact

variable [T2Space X] [SecondCountableTopology X] [CompactSpace X] [ConnectedSpace X]
    (b : A.Pure 1) {r d : ℕ}

theorem degree_iff_powers :
    0 < algebraicDegree b (Line.cl L) ↔
      ∃ m₀ : ℕ, ∀ m ≥ m₀, VeryAmple (Line.power L m) :=
  (positive_iff_degree_by_curvature b L).symm.trans (theorem_2_136 L)

theorem degree_iff_system :
    0 < algebraicDegree b (Line.cl L) ↔
      ∃ m : ℕ, 0 < m ∧ ∃ (k : ℕ) (β : H (k+1) ≃ₗ[ℂ] Global (Line.power L m))
        (f : X → Space k), Realizes β.toLinearMap f ∧ Chow.AlgebraicEmbedding A f := by
  constructor
  · intro hd
    obtain ⟨m₀,e⟩ := (degree_iff_powers L b).mp hd
    let m := m₀+1
    have hv := e m (Nat.le_succ _)
    refine ⟨m,Nat.succ_pos _,?_⟩
    obtain ⟨β,f,r⟩ := hv.exists_basis
    generalize Module.finrank ℂ (Global (Line.power L m)) = k at β f r
    cases k with
    | zero =>
      obtain ⟨x⟩ := (inferInstance : Nonempty X)
      exact (no_projective_zero (f x)).elim
    | succ k => exact ⟨k,β,f,r,r.algebraic⟩
  · rintro ⟨m,hm,k,β,f,r,_⟩
    exact (positive_iff_degree_by_curvature b L).mp
      (kodaira_converse L hm r.sections r.embedding.immersion)

/-- The initial reference line can be obtained at any point. No choice of
a particular uniformization model is used in this conclusion. -/
theorem point_algebraic (x : X) :
    let P := CurveIndex.point A.manifold (A.pure_iff.mpr b) x
    let M := DivisorMetric.divisorBundle (Principal.single P)
    algebraicDegree b (Line.cl M) = 1 ∧
      Chow.Algebraic A.object ∧ Chow.Projective A.object ∧
        ∃ m₀ : ℕ, ∀ m ≥ m₀, VeryAmple (Line.power M m) := by
  let P := CurveIndex.point A.manifold (A.pure_iff.mpr b) x
  let M := DivisorMetric.divisorBundle (Principal.single P)
  obtain ⟨hd,hp⟩ := positive_point b x
  have he := algebraic_of_positive M hp
  exact ⟨hd,he,he.projective,(theorem_2_136 M).mp hp⟩

end ANNS.ChapterIII.ComplexGeometry.CurveIntegration
