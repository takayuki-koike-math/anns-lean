module

public import ANNS.ChapterIII.CurveSmallDegree

/-! # ANNS III.2.177. The degree of a positive line bundle is positive -/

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

omit [T2Space X] [SecondCountableTopology X] [CompactSpace X] in
include b in
theorem coordinates_ge_two {n : ℕ} {F : X → ℙ ℂ (H n)} (hi : A.Immersion (projective n) F) :
    2 ≤ n := by
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  cases n with
  | zero => exact False.elim (no_projective_zero (F x))
  | succ n =>
    have h := LinearMap.finrank_le_finrank_of_injective
      (f:=((A.chart x).deriv ((projective (n+1)).chart (F x)) F x).toLinearMap) (hi x).2
    have he : (A.chart x).dim = 1 := b x
    have hw : ((projective (n+1)).chart (F x)).dim = n := ProjectiveMetric.pureStd n (F x)
    simp only [ComplexTangent.H,Module.finrank_pi,Fintype.card_fin,he,hw] at h
    omega

theorem degree_of_very_ample (h : VeryAmple L) : 0 < algebraicDegree b (Line.cl L) := by
  obtain ⟨e,F,hF⟩ := h.exists_basis
  have hl := coordinates_ge_two b hF.embedding.immersion
  by_contra! hd
  have hh := small_degree b _ hd
  rw [sections_dimension] at hh
  omega

theorem degree_of_positive (h : ∃ g : L.data.Metric,g.IsPositive) :
    0 < algebraicDegree b (Line.cl L) := by
  obtain ⟨m,hm⟩ := (theorem_2_136 L).mp h
  have h' := degree_of_very_ample b _ (hm m le_rfl)
  rw [power_degree] at h'
  exact pos_of_mul_pos_right h' (by positivity)

theorem positive_iff_degree :
    (∃ g : L.data.Metric,g.IsPositive) ↔ 0 < algebraicDegree b (Line.cl L) :=
  ⟨degree_of_positive b L,positive_of_degree b L⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.CurveIndex
