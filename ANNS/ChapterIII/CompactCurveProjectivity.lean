module

public import ANNS.ChapterIII.CurveProjectiveEmbedding

/-! # ANNS III.2.177. Projectivity and the sign of the curvature integral -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 220000

open Set Filter Function
open scoped Topology Classical
namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.CurveIndex

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent
open ANNS.ChapterII.SheafModules
open OrderedCech OrderedCech.Comparison
attribute [local instance] OrderedCech.has_ext
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5400
open Descent
variable {R : LocRingSpC}

open HolBundle HolBundle.Presentation HolBundle.Presentation.Hodge
open ANNS.NonnegativeCohomology
variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    {A : ComplexGeometry.Atlas X} (b : A.Pure 1)

attribute [local instance] carrierCompact
variable [SecondCountableTopology X] [ConnectedSpace X]
open Cartier Cartier.Twist Principal KodairaEmbedding
variable (L : HolBundle.Object A 1)

open ANNS.Projective
open scoped LinearAlgebra.Projectivization

theorem positive_iff_integral [MeasurableSpace X] [BorelSpace X]
    (G : Fundamental.Metric b) (h : L.data.Metric) :
    (∃ g : L.data.Metric,g.IsPositive) ↔
      0 < (Hodge.integral G (L.data.asBase (h.chernReal ⊤))).re := by
  rw [positive_iff_degree b L,CurveMass.integral_chern G L h,Complex.intCast_re]
  exact (Int.cast_pos (R:=ℝ)).symm

/-- ANNS III.2.177. The first part is quantitative, with target dimension g + 1.
The proof uses Riemann–Roch and the first-jet test, with no uniformization hypothesis. -/
theorem theorem_2_177 :
    (∃ F : X → ℙ ℂ (ComplexTangent.H ((genus A + 1) + 1)),
      A.ProperEmbedding (ProjectiveAtlas.standard (genus A + 1)) F) ∧
    ∀ M : HolBundle.Object A 1,
      (∃ g : M.data.Metric,g.IsPositive) ↔ 0 < algebraicDegree b (Line.cl M) :=
  ⟨embedding_dimension b (Nat.lt_succ_self _),positive_iff_degree b⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.CurveIndex
