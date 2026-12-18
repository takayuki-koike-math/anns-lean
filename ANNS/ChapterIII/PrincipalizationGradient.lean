module

public import ANNS.ChapterIII.ResolvedProjection

/-! # ANNS III.2.57 and III.2.71. Deriving the gradient inequality from the same local existence input as III.2.71. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical
open Coherence ANNS.ChapterII.SheafModules

variable {R T : LocRingSpC} {x : R.space} {U V W : Opens R.space} {n m k : ℕ}

namespace AnalyticGeometry

open QuotientCoherence (germAt germAt_res)

variable {A B : Set R.space} {D : Opens (H n)}

open LocalCoordinates

namespace Resolution

open LocRingSpC Modification Cartier Cartier.Pullback

attribute [local instance] OpenLift.incl_open

variable {S L : LocRingSpC} {φ : T ⟶ R} {ψ : S ⟶ T} {I : DefiningIdeal R}

namespace GradientBridge

open Crossings Principal Along ANNS.ChapterIII ANNS.ChapterIII.Gradient

variable {F : H n → ℂ} {a : H n}

/-- A single function is principalized only on a connected ball and only
over a singleton. The stronger compact-support gluing clause is not needed. -/
theorem principal_resolution (bm : PrincipalizationInput) (n : ℕ) :
    PrincipalResolution n := by
  intro F a hf hz hn
  obtain ⟨r,hr,he⟩ := Metric.mem_nhds_iff.mp hf.eventually_analyticAt
  let D : Opens (H n) := ⟨Metric.ball a r,Metric.isOpen_ball⟩
  have ha : a ∈ D := Metric.mem_ball_self hr
  have hD : AnalyticOnNhd ℂ F (D : Set (H n)) := fun _ hy ↦ he hy
  have hc : IsPreconnected (D : Set (H n)) := (convex_ball a r).isPreconnected
  let p : D := ⟨a,ha⟩
  obtain ⟨U,hu,T,π,b⟩ := bm.resolve (example_2_3_domain D) (principal_coherent hD)
    (nonzero hD hc ha hn) {p} isCompact_singleton
  exact resolved_at hD p (hu (mem_singleton _)) hz π b

theorem gradient_inequality (bm : PrincipalizationInput)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {Ω : Set E} {f : E → ℝ} {a : E} (ha : Ω ∈ 𝓝 a) (hf : AnalyticAt ℝ f a) :
    Inequality f a Ω :=
  Gradient.formula_164 (principal_resolution bm _) ha hf

theorem theorem_2_57 (bm : PrincipalizationInput) {Ω : Set (EuclideanSpace ℝ (Fin m))}
    {f : EuclideanSpace ℝ (Fin m) → ℝ} (ho : IsOpen Ω) (hf : AnalyticOnNhd ℝ f Ω)
    {a : EuclideanSpace ℝ (Fin m)} (ha : a ∈ Ω) :
    ∃ U : Set (EuclideanSpace ℝ (Fin m)), IsOpen U ∧ a ∈ U ∧ U ⊆ Ω ∧
      ∃ c > (0 : ℝ), ∃ θ ∈ Ioo (0 : ℝ) 1,
        ∀ x ∈ U, c * |f x - f a| ^ θ ≤ ‖fderiv ℝ f x‖ :=
  Gradient.theorem_2_57 (principal_resolution bm _) ho hf ha

end GradientBridge

end Resolution

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
