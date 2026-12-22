module

public import ANNS.ChapterIII.KodairaSystemMetric

/-! # ANNS v1.2 pp.484, 511–512. The equations, the line bundle, and the form for the same map -/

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
namespace ANNS.ChapterIII.ComplexGeometry.KodairaEmbedding

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent
open ProjectiveAtlas ProjectiveMetric HolBundle HolBundle.Presentation
open AnalyticGeometry ProjectiveMetric.QuotientLine Bidegree
open HolBundle.Presentation.Hodge

variable {X : Type} [TopologicalSpace X] {A : Atlas X} {n : ℕ}

variable {L : HolBundle.Object A 1} {σ : H (n+1) →ₗ[ℂ] Global L} {F : X → Space n}


variable [CompactSpace X]

/-- The equations concern the same map as the normalized curvature formula
and the given sections, with the ambient projective space fixed. -/
theorem Realizes.algebraic_metric (r : Realizes σ F) :
    Chow.AlgebraicEmbedding A F ∧
    r.systemMetric.IsPositive ∧ r.pulledForm = r.systemMetric.chernReal ⊤ ∧
    L.data.realD ⊤ 2 r.pulledForm = 0 ∧
    ∀ a : L.data.Display, ∀ x ∈ a.base,
      r.systemMetric.iCurvature a x = (2 * (Real.pi : ℂ)) • realAt r.pulledForm a x :=
  ⟨r.algebraic,r.system_positive,r.system_chern,r.closed,fun a _ hx ↦ r.curvature a hx⟩

theorem Realizes.projective (r : Realizes σ F) : Chow.Projective A.object :=
  r.algebraic.algebraic.projective

omit [CompactSpace X] in
theorem Realizes.kahler {m : ℕ} (a : A.Pure m) (r : Realizes σ F) :
    ∃ g : Fundamental.Metric a, g.Kahler ∧
      ∀ x, g.form.val x =
        realAt (Induced.form (X:=TopCat.of X) (F:=r.continuousMap) r.immersion)
          (Metric.center (Induced.line (X:=TopCat.of X) (F:=r.continuousMap)
            r.immersion).data a x).val x := by
  exact ⟨_,Induced.normalized_kahler (X:=TopCat.of X) (F:=r.continuousMap) r.immersion a,
    Induced.normalized_form (X:=TopCat.of X) (F:=r.continuousMap) r.immersion a⟩

variable [T2Space X] (L)

/-- All sufficiently high powers, in any basis, retaining both conclusions
for one realization. A nonempty source is not required. -/
theorem algebraic_systems_with_forms (p : ∃ h : L.data.Metric, h.IsPositive) :
    ∃ m₀ : ℕ, ∀ m ≥ m₀, VeryAmple (Line.power L m) ∧
      ∀ {k : ℕ} (b : H (k+1) ≃ₗ[ℂ] Global (Line.power L m)),
        ∃ (G : X → Space k) (r : Realizes b.toLinearMap G),
          Chow.AlgebraicEmbedding A G ∧
          r.systemMetric.IsPositive ∧ r.pulledForm = r.systemMetric.chernReal ⊤ ∧
          (Line.power L m).data.realD ⊤ 2 r.pulledForm = 0 := by
  obtain ⟨m₀,h⟩ := algebraic_systems L p
  refine ⟨m₀,fun m hm ↦ ⟨(h m hm).1,?_⟩⟩
  intro k b
  obtain ⟨G,r,he⟩ := (h m hm).2 b
  exact ⟨G,r,he,r.system_positive,r.system_chern,r.closed⟩

end ANNS.ChapterIII.ComplexGeometry.KodairaEmbedding
