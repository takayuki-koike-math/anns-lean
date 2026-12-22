import ANNS.ChapterIII.KodairaProjectiveForms

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 6100
set_option maxHeartbeats 1900000

section

open CategoryTheory TopologicalSpace
open ANNS.ChapterII ANNS.ChapterII.Ringed ANNS.ChapterIII
open ANNS.ChapterIII.ComplexGeometry
open HolBundle.Presentation ProjectiveMetric
open Bidegree Bidegree.WithFrame.Connection ComplexTangent

noncomputable section
variable {n m : ℕ} {X : LocRingSpC} (h : IsComplexManifold X)
    {f : X ⟶ Chow.target n} (hf : Chow.ProperEmbedding f)

example : h.chart.atlas.Immersion (ProjectiveAtlas.standard n) f.val.base :=
  Chow.immersion h hf

example : (Chow.hyperplane h hf).data.realD ⊤ 2 (Chow.pullback h hf) = 0 :=
  (Chow.kahler_form h hf).1

example (a : (Chow.hyperplane h hf).data.Display) (x : X.space) (hx : x ∈ a.base) :
    Fundamental.Positive (realAt (Chow.pullback h hf) a x) :=
  (Chow.kahler_form h hf).2 a x hx

example (p : PureDim X m) : (Chow.metric h hf p).Kahler :=
  (Chow.kahler h hf p).1

example (p : PureDim X m) (x : X.space) :
    (Chow.metric h hf p).form.val x =
      realAt (Chow.pullback h hf) (HolBundle.Presentation.Metric.center
        (Chow.hyperplane h hf).data ((pure_iff h.chart).mp p) x).val x :=
  (Chow.kahler h hf p).2 x

example (hp : Chow.Projective X) (p : PureDim X m) :
    ∃ g : Fundamental.Metric ((pure_iff h.chart).mp p), g.Kahler :=
  hp.kahler h p

open QuotientLine in
example (i : Fin (n+1)) (z : H n) :
    (metric n).weight (display i) (ProjectiveAtlas.point (ProjectiveAtlas.pivot i) z) =
    Real.log (1 + FubiniStudy.sq z) := by
  rw [QuotientLine.weight]
  simp [FubiniStudy.potential,FubiniStudy.radial]

open QuotientLine in
example (i : Fin (n+1)) :
    ((metric n).chernReal ⊤).val ⟨display i,le_top⟩ =
      d (direction (display i).domain)
        (dc (direction (display i).domain) ((metric n).localWeight (display i))) :=
  (metric n).formula_149 (display i)

end
end

section

noncomputable section
open CategoryTheory TopologicalSpace
open ANNS.ChapterII ANNS.ChapterII.Ringed ANNS.ChapterIII
open ANNS.ChapterIII.ComplexGeometry
open ComplexTangent Set HolBundle HolBundle.Presentation ProjectiveAtlas ProjectiveMetric
open KodairaEmbedding

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {A : Atlas X} {B : Atlas Y} {n : ℕ} {F : X → Space n}

example (f : A.object ⟶ B.object) :
    Chow.ProperEmbedding f ↔ A.ProperEmbedding B (Functions.base f) :=
  Chow.atlas_iff f

example (u : A.ProperEmbedding (standard n) F) :
    Chow.ProperEmbedding (Atlas.morphism u.immersion.regular) :=
  Chow.from_atlas u

example (u : A.ProperEmbedding (standard n) F) :
    ∃ (k : ℕ) (P : Fin k → Chow.Form n), (∀ i, ∃ d, (P i).IsHomogeneous d) ∧
      range F = Chow.zeros P ∧
      ∃ e : A.object ≅ (AnalyticGeometry.vanishing (Chow.target n) (Chow.zeros P)).object,
        e.hom ≫ (AnalyticGeometry.vanishing (Chow.target n) (Chow.zeros P)).inclusionMap =
          Atlas.morphism u.immersion.regular := by
  obtain ⟨_,k,P,hP,hr,e,he⟩ := Chow.of_proper_embedding u
  exact ⟨k,P,hP,hr,e,he⟩

variable [CompactSpace X] (L : HolBundle.Object A 1)

example (b : H (n+1) ≃ₗ[ℂ] Global L) (w : VeryAmple L) :
    ∃ G : X → Space n, Realizes b.toLinearMap G ∧ Chow.AlgebraicEmbedding A G :=
  w.algebraic_system b

example (w : VeryAmple L) : Chow.Algebraic A.object :=
  w.algebraic

variable [T2Space X]

example (h : L.data.Metric) (hp : h.IsPositive) : Chow.Algebraic A.object :=
  algebraic_of_positive L ⟨h,hp⟩

example (h : L.data.Metric) (hp : h.IsPositive) :
    ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ {k : ℕ} (b : H (k+1) ≃ₗ[ℂ] Global (Line.power L m)),
      ∃ G : X → Space k, Realizes b.toLinearMap G ∧ Chow.AlgebraicEmbedding A G := by
  obtain ⟨m₀,t⟩ := algebraic_systems L ⟨h,hp⟩
  exact ⟨m₀,fun m hm ↦ (t m hm).2⟩

end
end

noncomputable section
open CategoryTheory Set ANNS.ChapterII ANNS.ChapterII.Ringed ANNS.ChapterIII
open ComplexGeometry HolBundle HolBundle.Presentation KodairaEmbedding
open ProjectiveAtlas ProjectiveMetric ComplexTangent

variable {X : Type} [TopologicalSpace X] {A : Atlas X} {n m : ℕ}

example {f : A.object ⟶ Chow.target n} (hf : Chow.ProperEmbedding f) :
    ∃ (L : HolBundle.Object A 1) (h : L.data.Metric), h.IsPositive :=
  Chow.positive_hyperplane hf

example (p : Chow.Projective A.object) (a : A.Pure m) :
    ∃ g : Fundamental.Metric a, g.Kahler :=
  p.metric_of_atlas a

example (p : Chow.Algebraic A.object) : Chow.Projective A.object :=
  p.projective

variable {L : HolBundle.Object A 1} {σ : H (n+1) →ₗ[ℂ] Global L}
    {F : X → Space n} (r : Realizes σ F)

example : r.systemMetric.IsPositive := r.system_positive

example : r.pulledForm = r.systemMetric.chernReal ⊤ := r.system_chern

example : L.data.realD ⊤ 2 r.pulledForm = 0 := r.closed

example (a : L.data.Display) (x : X) (hx : x ∈ a.base) :
    r.systemMetric.iCurvature a x = (2 * (Real.pi : ℂ)) • realAt r.pulledForm a x :=
  r.curvature a hx

example (a : L.data.Display) (x : X) (hx : x ∈ a.base) :
    Fundamental.Positive ((2 * (Real.pi : ℂ)) • realAt r.pulledForm a x) :=
  r.positive_at a hx

include r in
example (a : A.Pure m) : ∃ g : Fundamental.Metric a, g.Kahler := by
  obtain ⟨g,hg,_⟩ := r.kahler a
  exact ⟨g,hg⟩

variable [CompactSpace X]
include r in
example : Chow.Projective A.object := r.projective

include r in
example : Chow.AlgebraicEmbedding A F ∧ r.systemMetric.IsPositive :=
  ⟨r.algebraic_metric.1,r.algebraic_metric.2.1⟩

variable [T2Space X]

example : (∃ (M : HolBundle.Object A 1) (h : M.data.Metric), h.IsPositive) ↔
    Chow.Algebraic A.object := Chow.positive_iff_algebraic

example : (∃ (M : HolBundle.Object A 1) (h : M.data.Metric), h.IsPositive) ↔
    Chow.Projective A.object := Chow.positive_iff_projective

example (p : ∃ h : L.data.Metric, h.IsPositive) :
    ∃ m₀ : ℕ, ∀ m ≥ m₀, VeryAmple (Line.power L m) ∧
      ∀ {k : ℕ} (b : H (k+1) ≃ₗ[ℂ] Global (Line.power L m)),
        ∃ (G : X → Space k) (r : Realizes b.toLinearMap G),
          Chow.AlgebraicEmbedding A G ∧
          r.systemMetric.IsPositive ∧ r.pulledForm = r.systemMetric.chernReal ⊤ ∧
          (Line.power L m).data.realD ⊤ 2 r.pulledForm = 0 :=
  algebraic_systems_with_forms L p

end

#print axioms ANNS.ChapterIII.ComplexGeometry.KodairaEmbedding.MetricTransfer.pd
#print axioms ANNS.ChapterIII.ComplexGeometry.KodairaEmbedding.MetricTransfer.pd_maps
#print axioms ANNS.ChapterIII.ComplexGeometry.KodairaEmbedding.MetricTransfer.pull_phi
#print axioms ANNS.ChapterIII.ComplexGeometry.KodairaEmbedding.MetricTransfer.pull_curvature
#print axioms ANNS.ChapterIII.ComplexGeometry.KodairaEmbedding.MetricTransfer.pull_chern
#print axioms ANNS.ChapterIII.ComplexGeometry.ProjectiveMetric.Induced.line
#print axioms ANNS.ChapterIII.ComplexGeometry.ProjectiveMetric.Induced.identityDisplay
#print axioms ANNS.ChapterIII.ComplexGeometry.ProjectiveMetric.Induced.metric
#print axioms ANNS.ChapterIII.ComplexGeometry.ProjectiveMetric.Induced.positive
#print axioms ANNS.ChapterIII.ComplexGeometry.ProjectiveMetric.Induced.form
#print axioms ANNS.ChapterIII.ComplexGeometry.ProjectiveMetric.Induced.form_eq
#print axioms ANNS.ChapterIII.ComplexGeometry.ProjectiveMetric.Induced.closed
#print axioms ANNS.ChapterIII.ComplexGeometry.ProjectiveMetric.Induced.read
#print axioms ANNS.ChapterIII.ComplexGeometry.ProjectiveMetric.Induced.positive_at
#print axioms ANNS.ChapterIII.ComplexGeometry.ProjectiveMetric.Induced.kahlerMetric
#print axioms ANNS.ChapterIII.ComplexGeometry.ProjectiveMetric.Induced.kahler
#print axioms ANNS.ChapterIII.ComplexGeometry.ProjectiveMetric.Induced.form_positive
#print axioms ANNS.ChapterIII.ComplexGeometry.ProjectiveMetric.Induced.scale_chart
#print axioms ANNS.ChapterIII.ComplexGeometry.ProjectiveMetric.Induced.normalized
#print axioms ANNS.ChapterIII.ComplexGeometry.ProjectiveMetric.Induced.normalized_kahler
#print axioms ANNS.ChapterIII.ComplexGeometry.ProjectiveMetric.Induced.normalized_form
#print axioms ANNS.ChapterIII.ComplexGeometry.Chow.immersion
#print axioms ANNS.ChapterIII.ComplexGeometry.Chow.hyperplane
#print axioms ANNS.ChapterIII.ComplexGeometry.Chow.pullback
#print axioms ANNS.ChapterIII.ComplexGeometry.Chow.kahler_form
#print axioms ANNS.ChapterIII.ComplexGeometry.Chow.metric
#print axioms ANNS.ChapterIII.ComplexGeometry.Chow.kahler
#print axioms ANNS.ChapterIII.ComplexGeometry.Chow.Projective.kahler
#print axioms ANNS.ChapterIII.ComplexGeometry.Chow.from_atlas
#print axioms ANNS.ChapterIII.ComplexGeometry.Chow.atlas_iff
#print axioms ANNS.ChapterIII.ComplexGeometry.Chow.AlgebraicEmbedding
#print axioms ANNS.ChapterIII.ComplexGeometry.Chow.of_proper_embedding
#print axioms ANNS.ChapterIII.ComplexGeometry.Chow.AlgebraicEmbedding.algebraic
#print axioms ANNS.ChapterIII.ComplexGeometry.KodairaEmbedding.Realizes.algebraic
#print axioms ANNS.ChapterIII.ComplexGeometry.KodairaEmbedding.VeryAmple.algebraic_system
#print axioms ANNS.ChapterIII.ComplexGeometry.KodairaEmbedding.VeryAmple.algebraic
#print axioms ANNS.ChapterIII.ComplexGeometry.KodairaEmbedding.algebraic_systems
#print axioms ANNS.ChapterIII.ComplexGeometry.KodairaEmbedding.algebraic_of_positive
#print axioms ANNS.ChapterIII.ComplexGeometry.Chow.positive_hyperplane
#print axioms ANNS.ChapterIII.ComplexGeometry.Chow.Projective.positive_line
#print axioms ANNS.ChapterIII.ComplexGeometry.Chow.Projective.metric_of_atlas
#print axioms ANNS.ChapterIII.ComplexGeometry.Chow.Algebraic.projective
#print axioms ANNS.ChapterIII.ComplexGeometry.Chow.positive_iff_algebraic
#print axioms ANNS.ChapterIII.ComplexGeometry.Chow.positive_iff_projective
#print axioms ANNS.ChapterIII.ComplexGeometry.KodairaEmbedding.Realizes.continuousMap
#print axioms ANNS.ChapterIII.ComplexGeometry.KodairaEmbedding.Realizes.immersion
#print axioms ANNS.ChapterIII.ComplexGeometry.KodairaEmbedding.Realizes.evaluationIso
#print axioms ANNS.ChapterIII.ComplexGeometry.KodairaEmbedding.Realizes.systemMetric
#print axioms ANNS.ChapterIII.ComplexGeometry.KodairaEmbedding.Realizes.system_positive
#print axioms ANNS.ChapterIII.ComplexGeometry.KodairaEmbedding.Realizes.pulledForm
#print axioms ANNS.ChapterIII.ComplexGeometry.KodairaEmbedding.Realizes.system_chern
#print axioms ANNS.ChapterIII.ComplexGeometry.KodairaEmbedding.Realizes.closed
#print axioms ANNS.ChapterIII.ComplexGeometry.KodairaEmbedding.Realizes.curvature
#print axioms ANNS.ChapterIII.ComplexGeometry.KodairaEmbedding.Realizes.positive_at
#print axioms ANNS.ChapterIII.ComplexGeometry.KodairaEmbedding.Realizes.algebraic_metric
#print axioms ANNS.ChapterIII.ComplexGeometry.KodairaEmbedding.Realizes.projective
#print axioms ANNS.ChapterIII.ComplexGeometry.KodairaEmbedding.Realizes.kahler
#print axioms ANNS.ChapterIII.ComplexGeometry.KodairaEmbedding.algebraic_systems_with_forms
