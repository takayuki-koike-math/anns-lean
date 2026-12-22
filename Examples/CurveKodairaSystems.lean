import ANNS.ChapterIII.CurveKodairaSystems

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
open Tangent FubiniStudy PoincareDescent
attribute [local instance] CurveIndex.carrierCompact

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {A : Atlas X}
    (L M F : HolBundle.Object A 1) (g : M.data.Metric) {r d n m : ℕ}

example (v : L.data.RealForms ⊤ 2) : reframe L L v = v := reframe_self L v

example (v : M.data.RealForms ⊤ 2) : reframe L F (reframe M L v) = reframe M F v :=
  reframe_trans M L F v

example (u : M.data.Iso L.data) :
    (transportedMetric u g).chernReal ⊤ = reframe M L (g.chernReal ⊤) :=
  transported_chern L M u g

example (v : F.data.Metric) (hv : UnitFrames F v) : v.chernReal ⊤ = 0 :=
  unit_chern F v hv

example (h : L.data.Metric) (s : ℝ) (hs : 0 < s) (hg : g.IsPositive)
    (he : h.chernReal ⊤ = s • reframe M L (g.chernReal ⊤)) : h.IsPositive :=
  positive_of_chern L M h g hs hg he

example (s : A.Biholo (standard 1)) :
    reframe (sphereLine s) L ((sphereMetric s).chernReal ⊤) = fs L (immersion s) :=
  sphere_chern L s

example (Λ : PeriodPair) :
    (restrictedFS Λ).chernReal ⊤ = fs (hyperplane Λ) (param_immersion Λ) :=
  restricted_chern Λ

example (Λ : PeriodPair) (e : A.Biholo (torusAtlas Λ)) :
    reframe (ellipticLine Λ e) L ((ellipticMetric Λ e).chernReal ⊤) =
      fs L ((param_immersion Λ).comp (immersion e)) :=
  elliptic_chern L Λ e

variable [T2Space X] [SecondCountableTopology X]
example (hf : HasFlatStructure F) : ∃ v : F.data.Metric, UnitFrames F v :=
  unit_frames F hf

variable [CompactSpace X] [ConnectedSpace X] (b : A.Pure 1)
example (d : ℕ) (v : F.data.Metric) (hv : UnitFrames F v) :
    (metricMF M F d g v).chernReal ⊤ =
      (d:ℝ) • reframe M (Line.tensor (Line.power M d) F) (g.chernReal ⊤) :=
  chernMF M F d g v hv

example (hr : 0 < r) (hd : 0 < d)
    (hM : algebraicDegree b (Line.cl M) = (r : ℤ))
    (hL : algebraicDegree b (Line.cl L) = (d : ℤ)) (hg : g.IsPositive) :
    let P := flatFactor L M r d
    HasFlatStructure P ∧ ∃ v : P.data.Metric, UnitFrames P v ∧ v.chernReal ⊤ = 0 := by
  obtain ⟨_,e,_,v,hu,hz,_⟩ := comparison_by_degree L b M hr hd hM hL g hg
  exact ⟨e,v,hu,hz⟩

example (hr : 0 < r) (hd : 0 < d)
    (hM : algebraicDegree b (Line.cl M) = (r : ℤ))
    (hL : algebraicDegree b (Line.cl L) = (d : ℤ)) (hg : g.IsPositive) :
    ∃ h : L.data.Metric, h.IsPositive ∧
      h.chernReal ⊤ = ((d : ℝ) / r) • reframe M L (g.chernReal ⊤) :=
  (prescribed_chern L b M hr hd hM hL g hg).2

example (s : A.Biholo (standard 1)) (hd : 0 < d)
    (hL : algebraicDegree b (Line.cl L) = (d : ℤ)) :
    ∃ h : L.data.Metric, h.IsPositive ∧ h.chernReal ⊤ = (d:ℝ) • fs L (immersion s) :=
  (sphere_prescribed L b s hd hL).2

example (Λ : PeriodPair) (e : A.Biholo (torusAtlas Λ)) (hd : 0 < d)
    (hL : algebraicDegree b (Line.cl L) = (d : ℤ)) :
    ∃ h : L.data.Metric, h.IsPositive ∧ h.chernReal ⊤ =
      ((d:ℝ) / 3) • fs L ((param_immersion Λ).comp (immersion e)) :=
  (elliptic_prescribed L b Λ e hd hL).2.2.2

variable {p : Y → X} (hp : IsCoveringMap p)
    (u : (Lift.atlas A hp.isLocalHomeomorph).Biholo diskAtlas)

example (i : X) {z : H 1} (hz : z ∈ ((PoincareDescent.pure hp u).coord i).target) :
    realAt ((canonicalMetric b hp u).chernReal ⊤) (diskFrame b hp u i)
      (((PoincareDescent.pure hp u).coord i).symm z) =
        (2 * Real.pi)⁻¹ • omegaCoeff (-1) 2 z :=
  disk_chern_at b hp u i hz

example (hd : 0 < d) (hL : algebraicDegree b (Line.cl L) = (d : ℤ)) :
    ∃ h : L.data.Metric, h.IsPositive ∧ h.chernReal ⊤ =
      ((d:ℝ) / (2 * (genus A:ℝ) - 2)) •
        reframe (canonical b) L ((canonicalMetric b hp u).chernReal ⊤) := by
  obtain ⟨_,_,h,hh,he,_⟩ := disk_prescribed L b hp u hd hL
  exact ⟨h,hh,he⟩

example : 0 < algebraicDegree b (Line.cl L) ↔
    ∃ m₀ : ℕ, ∀ m ≥ m₀, VeryAmple (Line.power L m) :=
  degree_iff_powers L b

example : 0 < algebraicDegree b (Line.cl L) ↔
    ∃ m : ℕ, 0 < m ∧ ∃ (k : ℕ) (β : H (k+1) ≃ₗ[ℂ] Global (Line.power L m))
      (f : X → Space k), Realizes β.toLinearMap f ∧ Chow.AlgebraicEmbedding A f :=
  degree_iff_system L b

include b in
example (x : X) : Chow.Algebraic A.object := (point_algebraic b x).2.1

variable [MeasurableSpace X] [BorelSpace X] (G : Fundamental.Metric b)
    {σ : H (n+1) →ₗ[ℂ] Global (Line.power L m)} {f : X → Space n} (t : Realizes σ f)
example : Hodge.integral G ((Line.power L m).data.asBase t.pulledForm) =
    (m:ℂ) * (algebraicDegree b (Line.cl L) : ℂ) :=
  system_integral L b G t

example (hm : 0 < m) : Hodge.integral G (L.data.asBase ((m:ℝ)⁻¹ • fs L t.immersion)) =
    (algebraicDegree b (Line.cl L) : ℂ) :=
  normalized_system_integral L b G t hm

example (hm : 0 < m) :
    Hodge.integral G ((Line.power L m).data.asBase t.pulledForm) =
      (m:ℂ) * Hodge.integral G (L.data.asBase ((m:ℝ)⁻¹ • fs L t.immersion)) :=
  projective_integrals L b G t hm

end

#print axioms ANNS.ChapterIII.ComplexGeometry.CurveIntegration.reframe_self
#print axioms ANNS.ChapterIII.ComplexGeometry.CurveIntegration.reframe_trans
#print axioms ANNS.ChapterIII.ComplexGeometry.CurveIntegration.reframe_smul
#print axioms ANNS.ChapterIII.ComplexGeometry.CurveIntegration.reframe_zero
#print axioms ANNS.ChapterIII.ComplexGeometry.CurveIntegration.reframe_eq
#print axioms ANNS.ChapterIII.ComplexGeometry.CurveIntegration.chern_of_weights
#print axioms ANNS.ChapterIII.ComplexGeometry.CurveIntegration.transported_chern
#print axioms ANNS.ChapterIII.ComplexGeometry.CurveIntegration.UnitFrames
#print axioms ANNS.ChapterIII.ComplexGeometry.CurveIntegration.unit_frames
#print axioms ANNS.ChapterIII.ComplexGeometry.CurveIntegration.unit_chern
#print axioms ANNS.ChapterIII.ComplexGeometry.CurveIntegration.positive_of_chern
#print axioms ANNS.ChapterIII.ComplexGeometry.CurveIntegration.metricMF
#print axioms ANNS.ChapterIII.ComplexGeometry.CurveIntegration.chernMF
#print axioms ANNS.ChapterIII.ComplexGeometry.CurveIntegration.chernMF_transfer
#print axioms ANNS.ChapterIII.ComplexGeometry.CurveIntegration.positiveMF_transfer
#print axioms ANNS.ChapterIII.ComplexGeometry.CurveIntegration.ratio_on_original
#print axioms ANNS.ChapterIII.ComplexGeometry.CurveIntegration.comparison_for_iso
#print axioms ANNS.ChapterIII.ComplexGeometry.CurveIntegration.comparison_by_degree
#print axioms ANNS.ChapterIII.ComplexGeometry.CurveIntegration.prescribed_chern
#print axioms ANNS.ChapterIII.ComplexGeometry.CurveIntegration.jacobian_pair
#print axioms ANNS.ChapterIII.ComplexGeometry.CurveIntegration.twice_pull
#print axioms ANNS.ChapterIII.ComplexGeometry.CurveIntegration.biholoMap
#print axioms ANNS.ChapterIII.ComplexGeometry.CurveIntegration.pull_chern_model
#print axioms ANNS.ChapterIII.ComplexGeometry.CurveIntegration.model_fs
#print axioms ANNS.ChapterIII.ComplexGeometry.CurveIntegration.sphere_chern
#print axioms ANNS.ChapterIII.ComplexGeometry.CurveIntegration.restricted_chern
#print axioms ANNS.ChapterIII.ComplexGeometry.CurveIntegration.elliptic_chern
#print axioms ANNS.ChapterIII.ComplexGeometry.CurveIntegration.sphere_prescribed
#print axioms ANNS.ChapterIII.ComplexGeometry.CurveIntegration.elliptic_prescribed
#print axioms ANNS.ChapterIII.ComplexGeometry.CurveIntegration.disk_chern_at
#print axioms ANNS.ChapterIII.ComplexGeometry.CurveIntegration.disk_prescribed
#print axioms ANNS.ChapterIII.ComplexGeometry.CurveIntegration.system_integral
#print axioms ANNS.ChapterIII.ComplexGeometry.CurveIntegration.normalized_system_integral
#print axioms ANNS.ChapterIII.ComplexGeometry.CurveIntegration.projective_integrals
#print axioms ANNS.ChapterIII.ComplexGeometry.CurveIntegration.degree_iff_powers
#print axioms ANNS.ChapterIII.ComplexGeometry.CurveIntegration.degree_iff_system
#print axioms ANNS.ChapterIII.ComplexGeometry.CurveIntegration.point_algebraic
