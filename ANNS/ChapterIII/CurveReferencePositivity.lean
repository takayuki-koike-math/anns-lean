module

public import ANNS.ChapterIII.CurveReferenceModels
public import ANNS.ChapterIII.CurvePositiveReference

/-! # ANNS v1.2 p.516. The curvature multiple determined by the two degrees -/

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
namespace ANNS.ChapterIII.ComplexGeometry.CurveReference

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent
open ANNS.Projective HolBundle ProjectiveAtlas ProjectiveMetric ProjectiveMetric.QuotientLine
open AnalyticGeometry AnalyticGeometry.CurveIndex
open QuotientCoherence (germAt)
open scoped LinearAlgebra.Projectivization

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {A : Atlas X} {B : Atlas Y}


open CurveIntegration WeierstrassPlane AnalyticGeometry.Potentials.FlatLines
open HolBundle.Presentation HolBundle.Presentation.Hodge KodairaEmbedding
variable [T2Space X] [SecondCountableTopology X] [CompactSpace X] [ConnectedSpace X]
    (a : A.Pure 1) (L M : HolBundle.Object A 1) {r d : ℕ}

theorem prescribed_curvature (g : M.data.Metric) (hg : g.IsPositive)
    (hr : 0 < r) (hd : 0 < d)
    (hM : algebraicDegree a (Line.cl M) = (r : ℤ))
    (hL : algebraicDegree a (Line.cl L) = (d : ℤ)) :
    HasFlatStructure (flatFactor L M r d) ∧
      ∃ h : L.data.Metric, h.IsPositive ∧
        ∀ x, centralCurvature h a x = ((d : ℝ) / r) • centralCurvature g a x := by
  obtain ⟨hf,_,H,_,hH,h,hp,he⟩ := compare_with_positive a L M hr hd hM hL g hg
  refine ⟨hf,h,hp,fun x ↦ ?_⟩
  rw [he,hH,← Nat.cast_smul_eq_nsmul ℝ d,smul_smul,div_eq_mul_inv,mul_comm]

theorem sphere_positive (s : A.Biholo (standard 1)) (hd : 0 < d)
    (hL : algebraicDegree a (Line.cl L) = (d : ℤ)) :
    HasFlatStructure (flatFactor L (sphereLine s) 1 d) ∧
      ∃ h : L.data.Metric, h.IsPositive ∧
        ∀ x, centralCurvature h a x = (d : ℝ) • centralCurvature (sphereMetric s) a x := by
  obtain ⟨e,hg⟩ := sphere_reference a s
  simpa only [Nat.cast_one,div_one] using
    prescribed_curvature a L (sphereLine s) _ hg (r:=1) (by decide) hd (by simpa using e) hL

theorem elliptic_positive (Λ : PeriodPair) (u : A.Biholo (torusAtlas Λ)) (hd : 0 < d)
    (hL : algebraicDegree a (Line.cl L) = (d : ℤ)) :
    HasFlatStructure (flatFactor L (ellipticLine Λ u) 3 d) ∧
      ∃ h : L.data.Metric, h.IsPositive ∧
        ∀ x, centralCurvature h a x = ((d : ℝ) / 3) • centralCurvature (ellipticMetric Λ u) a x := by
  obtain ⟨e,hg⟩ := elliptic_reference a Λ u
  simpa only [Nat.cast_ofNat] using
    prescribed_curvature a L (ellipticLine Λ u) _ hg (r:=3) (by decide) hd (by simpa using e) hL

end ANNS.ChapterIII.ComplexGeometry.CurveReference
