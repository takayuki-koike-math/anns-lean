module

public import ANNS.ChapterIII.CurveUniformizedRoots

/-! # ANNS v1.2 pp.516–517, III.2.177–178. Kodaira maps of powers of the very same reference bundle -/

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
namespace ANNS.ChapterIII.ComplexGeometry.CurveUniformization

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent
open ANNS.Projective HolBundle ProjectiveAtlas ProjectiveMetric ProjectiveMetric.QuotientLine
open AnalyticGeometry AnalyticGeometry.CurveIndex
open WeierstrassPlane
open ANNS.ChapterIII.FiberExpansion
open scoped LinearAlgebra.Projectivization

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {A : Atlas X}

open Atlas Tangent CurveReference CurveIntegration
attribute [local instance] CurveIndex.carrierCompact

variable [T2Space X] [SecondCountableTopology X] [CompactSpace X] [ConnectedSpace X]
    (b : A.Pure 1)

open KodairaEmbedding KodairaEmbedding.RootForms KodairaEmbedding.MetricTransfer
open HolBundle.Presentation HolBundle.Presentation.Hodge
open AnalyticGeometry.Potentials.FlatLines


/-- An indexed complete system and the metric on the original bundle defined
by that system. This metric need not coincide with the initial reference metric. -/
def System (M : HolBundle.Object A 1) (m : ℕ) : Prop :=
  ∃ (k : ℕ) (β : H (k+1) ≃ₗ[ℂ] Global (Line.power M m))
    (f : X → Space k) (t : Realizes β.toLinearMap f),
    Chow.AlgebraicEmbedding A f ∧
      ∃! h : M.data.Metric, powerMetric M h m = t.systemMetric ∧ h.IsPositive ∧
        h.chernReal ⊤ = (m:ℝ)⁻¹ • fs M t.immersion

omit [SecondCountableTopology X] in
theorem system_of_ample (M : HolBundle.Object A 1) {m : ℕ}
    (hm : 0 < m) (he : VeryAmple (Line.power M m)) : System M m := by
  obtain ⟨β,f,t⟩ := he.exists_basis
  generalize Module.finrank ℂ (Global (Line.power M m)) = k at β f t
  cases k with
  | zero =>
    obtain ⟨x⟩ := (inferInstance : Nonempty X)
    exact (no_projective_zero (f x)).elim
  | succ k => exact ⟨k,β,f,t,t.algebraic,exact_converse M hm t⟩

theorem reference_systems (w : Model A) :
    ∃ m₀ : ℕ, 0 < m₀ ∧ ∀ m ≥ m₀, System (reference b w) m := by
  obtain ⟨m₀,h⟩ := (theorem_2_136 (reference b w)).mp
    ⟨referenceMetric b w,reference_positive b w⟩
  exact ⟨m₀+1,Nat.succ_pos _,fun m hm ↦
    system_of_ample _ (by omega) (h m (by omega))⟩

theorem reference_embedding (w : Model A) :
    ∃ (m k : ℕ) (β : H (k+1) ≃ₗ[ℂ] Global (Line.power (reference b w) m))
      (f : X → Space k), 0 < m ∧ Realizes β.toLinearMap f ∧
        A.ProperEmbedding (standard k) f ∧ Chow.AlgebraicEmbedding A f := by
  obtain ⟨m,hm,h⟩ := reference_systems b w
  obtain ⟨k,β,f,t,he,_⟩ := h m le_rfl
  exact ⟨m,k,β,f,hm,t,he.choose,he⟩

end ANNS.ChapterIII.ComplexGeometry.CurveUniformization
