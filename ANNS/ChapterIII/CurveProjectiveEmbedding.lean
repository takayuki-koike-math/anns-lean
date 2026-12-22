module

public import ANNS.ChapterIII.CurvePositiveDegree
public import ANNS.ChapterIII.ChowProjective
public import ANNS.ChapterIII.CurveIntegralDegree

/-! # ANNS III.2.177. Embedding in every projective dimension n > g -/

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

theorem bundle_of_degree (d : ℤ) :
    ∃ M : HolBundle.Object A 1,algebraicDegree b (Line.cl M) = d := by
  obtain ⟨u,rfl⟩ := surjective b d
  obtain ⟨D,rfl⟩ := onto_divisors b u
  exact ⟨_,congrArg (algebraicDegree b) (lineOf_bundle A D).symm⟩

omit [T2Space X] [CompactSpace X] [SecondCountableTopology X] [ConnectedSpace X] in
theorem complete_system {k : ℕ} (h : VeryAmple L)
    (hd : Module.finrank ℂ (Global L) = k) :
    ∃ (e : ComplexTangent.H k ≃ₗ[ℂ] Global L) (F : X → ℙ ℂ (ComplexTangent.H k)),
      Realizes e.toLinearMap F := by
  subst k
  exact h.exists_basis

theorem embedding_system {n : ℕ} (hn : genus A < n)
    (hd : algebraicDegree b (Line.cl L) = (n:ℤ) + genus A) :
    ∃ (e : ComplexTangent.H (n+1) ≃ₗ[ℂ] Global L) (F : X → ℙ ℂ (ComplexTangent.H (n+1))),
      Realizes e.toLinearMap F := by
  have h : 2 * (genus A : ℤ) < algebraicDegree b (Line.cl L) := by omega
  apply complete_system L (very_ample_high b L h)
  rw [← sections_dimension]
  have he := linear_system b (Line.cl L) (by omega)
  omega

include b
theorem embedding_dimension {n : ℕ} (hn : genus A < n) :
    ∃ F : X → ℙ ℂ (ComplexTangent.H (n+1)),A.ProperEmbedding (ProjectiveAtlas.standard n) F := by
  obtain ⟨M,hM⟩ := bundle_of_degree b ((n:ℤ) + genus A)
  obtain ⟨_,F,h⟩ := embedding_system b M hn hM
  exact ⟨F,h.embedding,h.embedding.embedding.continuous.isProperMap⟩

theorem projective_equations {n : ℕ} (hn : genus A < n) :
    ∃ (F : X → ℙ ℂ (ComplexTangent.H (n+1))) (r : ℕ) (P : Fin r → Chow.Form n),
      A.ProperEmbedding (ProjectiveAtlas.standard n) F ∧
      (∀ i, ∃ d, (P i).IsHomogeneous d) ∧ range F = Chow.zeros P := by
  obtain ⟨F,hF⟩ := embedding_dimension b hn
  obtain ⟨r,P,h,e⟩ := Chow.chow hF.image.analytic
  exact ⟨F,r,P,hF,h,e⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.CurveIndex
