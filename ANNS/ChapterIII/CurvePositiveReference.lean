module

public import ANNS.ChapterIII.CurveFlatTwist
public import ANNS.ChapterIII.CurveRootCurvature

/-! # ANNS v1.2 p.516. Comparison with a positive reference bundle

For arbitrary positive degrees r and d, equip L^r with the metric
transported from M^d ⊗ F, then take its root on the given L. Keep
the curvature identities as well as the existence of a positive metric.
-/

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
namespace ANNS.ChapterIII.ComplexGeometry.CurveIntegration

open ANNS.ChapterII ANNS.ChapterII.Ringed
open HolBundle HolBundle.Presentation HolBundle.Presentation.Hodge
open AnalyticGeometry AnalyticGeometry.Potentials.FlatLines
open AnalyticGeometry.CurveIndex
attribute [local instance] CurveIndex.carrierCompact

variable {X : Type} [TopologicalSpace X] {A : Atlas X}

open KodairaEmbedding
variable [T2Space X] [SecondCountableTopology X] [CompactSpace X] [ConnectedSpace X]
    (b : A.Pure 1) (L M : HolBundle.Object A 1) {r d : ℕ}

theorem compare_with_positive (hr : 0 < r) (hd : 0 < d)
    (hM : algebraicDegree b (Line.cl M) = (r : ℤ))
    (hL : algebraicDegree b (Line.cl L) = (d : ℤ))
    (g : M.data.Metric) (hg : g.IsPositive) :
    HasFlatStructure (flatFactor L M r d) ∧
    HolBundle.Isomorphic (Line.tensor (Line.power M d) (flatFactor L M r d)) (Line.power L r) ∧
    ∃ H : (Line.power L r).data.Metric, H.IsPositive ∧
      (∀ x : X, centralCurvature H b x = d • centralCurvature g b x) ∧
      ∃ h : L.data.Metric, h.IsPositive ∧
        ∀ x : X, centralCurvature h b x = (r : ℝ)⁻¹ • centralCurvature H b x := by
  have hf : HasFlatStructure (flatFactor L M r d) :=
    flatFactor_unitary L M r d b hM hL
  obtain ⟨Q,hu,_,⟨u⟩⟩ := positive_power_presentation L M r d hf
  let k := twistMetric M Q g hu d
  let H := transportedMetric u k
  have hH : H.IsPositive := transported_positive u k (twist_positive M Q g hu d hd hg)
  refine ⟨hf,factor_iso L M r d,H,hH,?_,rootMetric L L.data.metric_exists.some H,
    root_positive L _ H hr hH,curvature_root b L _ H hr⟩
  intro x
  exact (transported_curvature b u k x).trans (twist_curvature b M Q g hu d x)

/-- Start with any single positive line bundle. The new metric lives on L. -/
theorem positive_of_reference (g : M.data.Metric) (hg : g.IsPositive)
    (hd : 0 < algebraicDegree b (Line.cl L)) :
    ∃ h : L.data.Metric, h.IsPositive := by
  have hr := (positive_iff_degree_by_curvature b M).mp ⟨g,hg⟩
  obtain ⟨r,pr,er⟩ : ∃ r : ℕ, 0 < r ∧ algebraicDegree b (Line.cl M) = (r : ℤ) :=
    ⟨(algebraicDegree b (Line.cl M)).toNat,by omega,by omega⟩
  obtain ⟨d,pd,ed⟩ : ∃ d : ℕ, 0 < d ∧ algebraicDegree b (Line.cl L) = (d : ℤ) :=
    ⟨(algebraicDegree b (Line.cl L)).toNat,by omega,by omega⟩
  obtain ⟨_,_,_,_,_,h,hh,_⟩ := compare_with_positive b L M pr pd er ed g hg
  exact ⟨h,hh⟩

end ANNS.ChapterIII.ComplexGeometry.CurveIntegration
