import ANNS.ChapterIII.CurveProjectivityByMetrics

noncomputable section
open CategoryTheory TopologicalSpace
open ANNS.ChapterIII.ComplexGeometry ANNS.Projective
open HolBundle HolBundle.Presentation HolBundle.Presentation.Hodge
open AnalyticGeometry AnalyticGeometry.Potentials.FlatLines AnalyticGeometry.CurveIndex
open CurveIntegration
open scoped LinearAlgebra.Projectivization

variable {X : Type} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
    [CompactSpace X] [ConnectedSpace X] {A : Atlas X} (b : A.Pure 1)
    (L M : HolBundle.Object A 1) (d r : ℕ)

example : HasFlatStructure L ↔ algebraicDegree b (Line.cl L) = 0 :=
  unitary_iff_degree_zero b L

example (he : algebraicDegree b (Line.cl L) = 0) :
    SpaceBundle.Flat.definition_2_123 A.object L.sheaf 1 :=
  (unitary_iff_degree_zero b L).mpr he

example [MeasurableSpace X] [BorelSpace X] (G : Fundamental.Metric b)
    (h : L.data.Metric) :
    Hodge.integral G (L.data.asBase (h.chernReal ⊤)) =
      (algebraicDegree b (Line.cl L) : ℂ) :=
  chern_degree L G h

example [MeasurableSpace X] [BorelSpace X] (G : Fundamental.Metric b)
    (h : L.data.Metric) (hp : h.IsPositive) :
    0 < algebraicDegree b (Line.cl L) := by
  have he := integral_pos G L h hp
  rw [chern_degree,Complex.intCast_re] at he
  exact Int.cast_pos.mp he

example (hr : algebraicDegree b (Line.cl M) = (r : ℤ))
    (hd : algebraicDegree b (Line.cl L) = (d : ℤ)) :
    algebraicDegree b (Line.cl (flatFactor L M r d)) = 0 :=
  flatFactor_degree L M r d b hr hd

example (hr : algebraicDegree b (Line.cl M) = (r : ℤ))
    (hd : algebraicDegree b (Line.cl L) = (d : ℤ)) :
    HasFlatStructure (flatFactor L M r d) :=
  flatFactor_unitary L M r d b hr hd

example : HolBundle.Isomorphic (Line.tensor (Line.power M d) (flatFactor L M r d))
    (Line.power L r) :=
  factor_iso L M r d

example (h : HasFlatStructure (flatFactor L M r d)) :
    ∃ Q : HolBundle.Object A 1, Q.data.IsUnitaryFlat ∧
      HolBundle.Isomorphic (flatFactor L M r d) Q ∧
      HolBundle.Isomorphic (Line.tensor (Line.power M d) Q) (Line.power L r) :=
  positive_power_presentation L M r d h

example (g : M.data.Metric) (Q : HolBundle.Object A 1) (v : Q.data.IsUnitaryFlat)
    (hd : 0 < d) (hg : g.IsPositive) :
    (twistMetric M Q g v d).IsPositive :=
  twist_positive M Q g v d hd hg

example (g : M.data.Metric) (Q : HolBundle.Object A 1) (v : Q.data.IsUnitaryFlat)
    (x : X) :
    centralCurvature (twistMetric M Q g v d) b x = d • centralCurvature g b x :=
  twist_curvature b M Q g v d x

example (u : M.data.Iso L.data) (g : M.data.Metric) (x : X) :
    centralCurvature (transportedMetric u g) b x = centralCurvature g b x :=
  transported_curvature b u g x

example (h : L.data.Metric) (k : (Line.power L r).data.Metric)
    (hr : 0 < r) (x : X) :
    centralCurvature (KodairaEmbedding.rootMetric L h k) b x =
      (r : ℝ)⁻¹ • centralCurvature k b x :=
  curvature_root b L h k hr x

example (g : M.data.Metric) (hg : g.IsPositive) (hr : 0 < r) (hd : 0 < d)
    (hM : algebraicDegree b (Line.cl M) = (r : ℤ))
    (hL : algebraicDegree b (Line.cl L) = (d : ℤ)) :
    ∃ h : L.data.Metric, h.IsPositive ∧
      ∀ x : X, centralCurvature h b x = (r : ℝ)⁻¹ • (d • centralCurvature g b x) := by
  obtain ⟨_,_,H,_,e,h,hh,k⟩ := compare_with_positive b L M hr hd hM hL g hg
  exact ⟨h,hh,fun x ↦ by rw [k,e]⟩

example (g : M.data.Metric) (hg : g.IsPositive)
    (hd : 0 < algebraicDegree b (Line.cl L)) :
    ∃ h : L.data.Metric, h.IsPositive :=
  positive_of_reference b L M g hg hd

example (x : X) :
    let P := CurveIndex.point A.manifold (A.pure_iff.mpr b) x
    let M := DivisorMetric.divisorBundle (Principal.single P)
    algebraicDegree b (Line.cl M) = 1 ∧ ∃ h : M.data.Metric, h.IsPositive :=
  positive_point b x

example :
    ∃ n : ℕ, ∃ F : X → ℙ ℂ (ANNS.ChapterIII.ComplexTangent.H (n+1)),
      A.ProperEmbedding (ProjectiveAtlas.standard n) F :=
  (projective_and_positive b).1

example : (∃ h : L.data.Metric, h.IsPositive) ↔ 0 < algebraicDegree b (Line.cl L) :=
  (projective_and_positive b).2 L

#print axioms ANNS.ChapterIII.ComplexGeometry.CurveIntegration.evaluate_degree
#print axioms ANNS.ChapterIII.ComplexGeometry.CurveIntegration.chern_degree
#print axioms ANNS.ChapterIII.ComplexGeometry.CurveIntegration.unitary_iff_degree_zero
#print axioms ANNS.ChapterIII.ComplexGeometry.CurveIntegration.positive_iff_degree_by_curvature
#print axioms ANNS.ChapterIII.ComplexGeometry.CurveIntegration.flatFactor
#print axioms ANNS.ChapterIII.ComplexGeometry.CurveIntegration.flatFactor_class
#print axioms ANNS.ChapterIII.ComplexGeometry.CurveIntegration.factor_iso
#print axioms ANNS.ChapterIII.ComplexGeometry.CurveIntegration.positive_power_presentation
#print axioms ANNS.ChapterIII.ComplexGeometry.CurveIntegration.flatFactor_degree
#print axioms ANNS.ChapterIII.ComplexGeometry.CurveIntegration.flatFactor_unitary
#print axioms ANNS.ChapterIII.ComplexGeometry.CurveIntegration.transportedNorm
#print axioms ANNS.ChapterIII.ComplexGeometry.CurveIntegration.transportedMetric
#print axioms ANNS.ChapterIII.ComplexGeometry.CurveIntegration.transported_weight
#print axioms ANNS.ChapterIII.ComplexGeometry.CurveIntegration.transported_positive
#print axioms ANNS.ChapterIII.ComplexGeometry.CurveIntegration.twistMetric
#print axioms ANNS.ChapterIII.ComplexGeometry.CurveIntegration.twist_weight
#print axioms ANNS.ChapterIII.ComplexGeometry.CurveIntegration.twist_positive
#print axioms ANNS.ChapterIII.ComplexGeometry.CurveIntegration.transported_curvature
#print axioms ANNS.ChapterIII.ComplexGeometry.CurveIntegration.curvature_root
#print axioms ANNS.ChapterIII.ComplexGeometry.CurveIntegration.twist_curvature
#print axioms ANNS.ChapterIII.ComplexGeometry.CurveIntegration.compare_with_positive
#print axioms ANNS.ChapterIII.ComplexGeometry.CurveIntegration.positive_of_reference
#print axioms ANNS.ChapterIII.ComplexGeometry.CurveIntegration.positive_point
#print axioms ANNS.ChapterIII.ComplexGeometry.CurveIntegration.embedding_of_metric
#print axioms ANNS.ChapterIII.ComplexGeometry.CurveIntegration.projective_and_positive
