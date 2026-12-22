import ANNS.ChapterIII.CurveModelProjectivity

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1700000
set_option maxRecDepth 6000
open Filter Set ANNS.Projective ANNS.ChapterIII
open ComplexGeometry ComplexGeometry.WeierstrassPlane ComplexGeometry.ProjectiveAtlas ComplexTangent
open scoped Topology PeriodPair LinearAlgebra.Projectivization
noncomputable section
open HolBundle KodairaEmbedding
open AnalyticGeometry AnalyticGeometry.CurveIndex
open ANNS.ChapterII ANNS.ChapterII.Ringed
attribute [local instance] compactTorus connectedTorus hausdorffTorus
open CurveReference Picard.Curve ProjectiveMetric ProjectiveMetric.QuotientLine
open CurveIntegration AnalyticGeometry.Potentials.FlatLines
open HolBundle.Presentation HolBundle.Presentation.Hodge
attribute [local instance] sphere_countable sphere_connected

open CategoryTheory Atlas Bidegree Bidegree.WithFrame.Connection RootForms
open Tangent FubiniStudy CurveUniformization
attribute [local instance] CurveIndex.carrierCompact

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {A : Atlas X}
    {Λ : Submodule ℤ ℂ} {τ : ℂ}

example (hn : TranslationCurve.PlaneCover.Normalized Λ τ) :
    (periods τ hn.1).lattice = Λ := CurveUniformization.lattice hn

example (h : TranslationCurve.PlaneCover.MarkedElliptic A) :
    ∃ P : PeriodPair, P.ω₁ = 1 ∧ 0 < P.ω₂.im ∧ Nonempty (A.Biholo (torusAtlas P)) := by
  obtain ⟨P,⟨h₁,h₂⟩,e⟩ := marked_model h
  exact ⟨P,h₁,h₂,e⟩

example : CurveUniformization.number 0 = 1 := number_zero
example : CurveUniformization.number 1 = 3 := number_one
example : CurveUniformization.number 2 = 2 := number_large (by decide : 1 < 2)
example : CurveUniformization.number 5 = 8 := number_large (by decide : 1 < 5)

variable [T2Space X] [SecondCountableTopology X] [CompactSpace X] [ConnectedSpace X]
    (b : A.Pure 1) (w : CurveUniformization.Model A) (L : HolBundle.Object A 1)

include b in
example : Nonempty (CurveUniformization.Model A) := uniformized b

include b in
example : genus A = 0 ↔ Spherical A := (genus_types b).1

include b in
example : genus A = 1 ↔ EllipticType A := (genus_types b).2.1

include b in
example : 1 < genus A ↔ DiskType A := (genus_types b).2.2

example : algebraicDegree b (Line.cl (reference b w)) = (CurveUniformization.number (genus A) : ℤ) :=
  reference_degree b w

example : (referenceMetric b w).IsPositive := reference_positive b w

example (s : A.Biholo (standard 1)) :
    reframe (reference b (.sphere s)) L ((referenceMetric b (.sphere s)).chernReal ⊤) =
      fs L (CurveReference.immersion s) := spherical_form b s L

example (P : PeriodPair) (hP : Marked P) (u : A.Biholo (torusAtlas P)) :
    reframe (reference b (.torus P hP u)) L ((referenceMetric b (.torus P hP u)).chernReal ⊤) =
      fs L ((param_immersion P).comp (CurveReference.immersion u)) := elliptic_form b P hP u L

example (h : L.data.Metric) (hh : h.IsPositive) : 0 < algebraicDegree b (Line.cl L) :=
  degree_of_metric b L h hh

example : Prescribed b w L ↔ 0 < algebraicDegree b (Line.cl L) := prescribed_iff b w L

example : ∃ m₀ : ℕ, 0 < m₀ ∧ ∀ m ≥ m₀, CurveUniformization.System (reference b w) m :=
  reference_systems b w

example : ∃ M : HolBundle.Object A 1, algebraicDegree b (Line.cl M) = (CurveUniformization.number (genus A) : ℤ) ∧
    ∃ h : M.data.Metric, h.IsPositive := by
  obtain ⟨v,_,he,hp,_⟩ := common_reference b
  exact ⟨_,he,_,hp⟩

include b in
example : ∃ n : ℕ, ∃ F : X → ℙ ℂ (H (n+1)), A.ProperEmbedding (standard n) F :=
  (via_uniformization b).1

example : (∃ h : L.data.Metric, h.IsPositive) ↔ 0 < algebraicDegree b (Line.cl L) :=
  (via_uniformization b).2 L

include b in
example : Chow.Algebraic A.object := by
  obtain ⟨v⟩ := uniformized b
  obtain ⟨_,_,_,_,_,_,_,he⟩ := reference_embedding b v
  exact he.algebraic

example {d : ℕ} (hd : 0 < d) (hL : algebraicDegree b (Line.cl L) = (d : ℤ)) :
    HasFlatStructure (flatFactor L (reference b w) (CurveUniformization.number (genus A)) d) :=
  (metric_of_degree b w L hd hL).1

example [MeasurableSpace X] [BorelSpace X] (G : Fundamental.Metric b) :
    Hodge.integral G ((reference b w).data.asBase ((referenceMetric b w).chernReal ⊤)) =
      (CurveUniformization.number (genus A) : ℂ) := reference_integral b G w

end

#print axioms ANNS.ChapterIII.ComplexGeometry.CurveUniformization.Marked
#print axioms ANNS.ChapterIII.ComplexGeometry.CurveUniformization.independent
#print axioms ANNS.ChapterIII.ComplexGeometry.CurveUniformization.periods
#print axioms ANNS.ChapterIII.ComplexGeometry.CurveUniformization.lattice
#print axioms ANNS.ChapterIII.ComplexGeometry.CurveUniformization.transport
#print axioms ANNS.ChapterIII.ComplexGeometry.CurveUniformization.marked_model
#print axioms ANNS.ChapterIII.ComplexGeometry.CurveUniformization.Model
#print axioms ANNS.ChapterIII.ComplexGeometry.CurveUniformization.punctured_noncompact
#print axioms ANNS.ChapterIII.ComplexGeometry.CurveUniformization.from_cover
#print axioms ANNS.ChapterIII.ComplexGeometry.CurveUniformization.uniformized
#print axioms ANNS.ChapterIII.ComplexGeometry.CurveUniformization.degree_of_metric
#print axioms ANNS.ChapterIII.ComplexGeometry.CurveUniformization.genus_of_disk
#print axioms ANNS.ChapterIII.ComplexGeometry.CurveUniformization.Spherical
#print axioms ANNS.ChapterIII.ComplexGeometry.CurveUniformization.EllipticType
#print axioms ANNS.ChapterIII.ComplexGeometry.CurveUniformization.DiskType
#print axioms ANNS.ChapterIII.ComplexGeometry.CurveUniformization.cases_of_model
#print axioms ANNS.ChapterIII.ComplexGeometry.CurveUniformization.genus_types
#print axioms ANNS.ChapterIII.ComplexGeometry.CurveUniformization.reference
#print axioms ANNS.ChapterIII.ComplexGeometry.CurveUniformization.referenceMetric
#print axioms ANNS.ChapterIII.ComplexGeometry.CurveUniformization.sphere_metric
#print axioms ANNS.ChapterIII.ComplexGeometry.CurveUniformization.elliptic_metric
#print axioms ANNS.ChapterIII.ComplexGeometry.CurveUniformization.disk_metric
#print axioms ANNS.ChapterIII.ComplexGeometry.CurveUniformization.reference_positive
#print axioms ANNS.ChapterIII.ComplexGeometry.CurveUniformization.number
#print axioms ANNS.ChapterIII.ComplexGeometry.CurveUniformization.number_zero
#print axioms ANNS.ChapterIII.ComplexGeometry.CurveUniformization.number_one
#print axioms ANNS.ChapterIII.ComplexGeometry.CurveUniformization.number_large
#print axioms ANNS.ChapterIII.ComplexGeometry.CurveUniformization.number_pos
#print axioms ANNS.ChapterIII.ComplexGeometry.CurveUniformization.reference_degree
#print axioms ANNS.ChapterIII.ComplexGeometry.CurveUniformization.reference_degree_positive
#print axioms ANNS.ChapterIII.ComplexGeometry.CurveUniformization.reference_integral
#print axioms ANNS.ChapterIII.ComplexGeometry.CurveUniformization.spherical_form
#print axioms ANNS.ChapterIII.ComplexGeometry.CurveUniformization.elliptic_form
#print axioms ANNS.ChapterIII.ComplexGeometry.CurveUniformization.hyperbolic_form
#print axioms ANNS.ChapterIII.ComplexGeometry.CurveUniformization.reference_comparison
#print axioms ANNS.ChapterIII.ComplexGeometry.CurveUniformization.metric_of_degree
#print axioms ANNS.ChapterIII.ComplexGeometry.CurveUniformization.Prescribed
#print axioms ANNS.ChapterIII.ComplexGeometry.CurveUniformization.prescribed_iff
#print axioms ANNS.ChapterIII.ComplexGeometry.CurveUniformization.metric_iff
#print axioms ANNS.ChapterIII.ComplexGeometry.CurveUniformization.System
#print axioms ANNS.ChapterIII.ComplexGeometry.CurveUniformization.system_of_ample
#print axioms ANNS.ChapterIII.ComplexGeometry.CurveUniformization.reference_systems
#print axioms ANNS.ChapterIII.ComplexGeometry.CurveUniformization.reference_embedding
#print axioms ANNS.ChapterIII.ComplexGeometry.CurveUniformization.common_reference
#print axioms ANNS.ChapterIII.ComplexGeometry.CurveUniformization.via_uniformization
