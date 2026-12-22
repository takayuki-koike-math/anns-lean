module

public import ANNS.ChapterIII.CurveDegreeComparison
public import ANNS.ChapterIII.LineBundleOperations

/-! # ANNS v1.2, III.2.177. The degree-zero factor in the proof on p.516

Here r and d are the positive integral degrees of M and L. The flat
factor is an actual holomorphic line bundle. We also record a choice of
unitary presentation and the isomorphism needed to transport the metric.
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

variable (L M : HolBundle.Object A 1) (r d : ℕ)

/-- The factor F = L^r ⊗ M^(-d) from the proof of III.2.177. -/
def flatFactor : HolBundle.Object A 1 :=
  Line.tensor (Line.power L r) (Line.dual (Line.power M d))

theorem flatFactor_class :
    Line.cl (flatFactor L M r d) = r • Line.cl L - d • Line.cl M := by
  rw [flatFactor,Line.tensor_class,Line.dual_class,Line.power_class,Line.power_class,sub_eq_add_neg]

theorem factor_iso :
    HolBundle.Isomorphic (Line.tensor (Line.power M d) (flatFactor L M r d)) (Line.power L r) := by
  rw [← Line.eq_iff,Line.tensor_class,flatFactor_class,Line.power_class,Line.power_class,
    add_comm,sub_add_cancel]

variable [T2Space X] [SecondCountableTopology X]

theorem positive_power_presentation (hf : HasFlatStructure (flatFactor L M r d)) :
    ∃ Q : HolBundle.Object A 1, Q.data.IsUnitaryFlat ∧
      HolBundle.Isomorphic (flatFactor L M r d) Q ∧
      HolBundle.Isomorphic (Line.tensor (Line.power M d) Q) (Line.power L r) := by
  obtain ⟨Q,hq,hu⟩ := (presentation_iff _).mp hf
  have e := (HolBundle.isomorphic_iff _ _).mpr hq
  refine ⟨Q,hu,e,?_⟩
  have he := (Line.eq_iff _ _).mpr e
  rw [← Line.eq_iff,Line.tensor_class,← he,← Line.tensor_class]
  exact (Line.eq_iff _ _).mpr (factor_iso L M r d)

variable [CompactSpace X] [ConnectedSpace X] (b : A.Pure 1)

theorem flatFactor_degree
    (hr : algebraicDegree b (Line.cl M) = (r : ℤ))
    (hd : algebraicDegree b (Line.cl L) = (d : ℤ)) :
    algebraicDegree b (Line.cl (flatFactor L M r d)) = 0 := by
  rw [flatFactor_class,map_sub,map_nsmul,map_nsmul,hr,hd,
    nsmul_eq_mul,nsmul_eq_mul,mul_comm,sub_self]

theorem flatFactor_unitary
    (hr : algebraicDegree b (Line.cl M) = (r : ℤ))
    (hd : algebraicDegree b (Line.cl L) = (d : ℤ)) :
    SpaceBundle.Flat.definition_2_123 A.object (flatFactor L M r d).sheaf 1 :=
  (unitary_iff_degree_zero b _).mpr (flatFactor_degree L M r d b hr hd)

end ANNS.ChapterIII.ComplexGeometry.CurveIntegration
