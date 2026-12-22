module

public import ANNS.ChapterIII.CurveSphereJets

/-! # ANNS v1.2 p.517, III.2.178. The sphere case from sections of a single point -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6400
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 260000

open Set Filter Function
open scoped Topology Classical
namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.CurveTypes

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent
open ANNS.ChapterII.SheafModules
open OrderedCech OrderedCech.Comparison
attribute [local instance] OrderedCech.has_ext
open Descent CurveIndex

variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    {A : Atlas X} (b : A.Pure 1)
attribute [local instance] CurveIndex.carrierCompact
variable [SecondCountableTopology X] [ConnectedSpace X]

open Principal HolBundle HolBundle.Presentation KodairaEmbedding
open ANNS.Projective
open scoped LinearAlgebra.Projectivization


open ProjectiveAtlas ProjectiveMetric

include b in
theorem sphere_system (hg : genus A = 0) (P : Weil.Component A.object) :
    let M := DivisorMetric.divisorBundle (single P)
    ∃ (e : H (1+1) ≃ₗ[ℂ] Global M) (F : X → ℙ ℂ (H (1+1))), Realizes e.toLinearMap F := by
  let M := DivisorMetric.divisorBundle (single P)
  have he : Line.cl M = lineOf A.manifold (single P) := (lineOf_bundle A (single P)).symm
  have hv : VeryAmple M := one_very_ample b M hg (by rw [he,value_one])
  apply complete_system M hv
  rw [← sections_dimension,he,degree_one_sections b hg]

include b in
theorem sphere_of_zero (hg : genus A = 0) : Nonempty (A.Biholo (standard 1)) := by
  let _ := standard_connected 1
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  obtain ⟨_,F,t⟩ := sphere_system b hg (point A.manifold (A.pure_iff.mpr b) x)
  have h : A.ProperEmbedding (standard 1) F :=
    ⟨t.embedding,t.embedding.embedding.continuous.isProperMap⟩
  exact ⟨h.biholo_of_dim (fun y ↦ (b y).trans (pureStd 1 (F y)).symm)⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.CurveTypes
