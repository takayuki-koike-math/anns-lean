module

public import ANNS.ChapterIII.DivisorAttachedMetric
public import ANNS.ChapterIII.LelongPoincareIdentity

/-! # ANNS III.2.139–140. The coefficient current of a log norm and its normalization in (195) -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 220000

open Set Filter Function
open scoped Topology Classical
namespace ANNS.ChapterIII.ComplexGeometry.DivisorMetric

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent
open AnalyticGeometry AnalyticGeometry.Integration.Lelong
open Plurisubharmonic Plurisubharmonic.Poles Plurisubharmonic.Representation
open MeasureTheory
open scoped ContDiff Manifold ComplexOrder ComplexConjugate
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5400
variable {n : ℕ} {Ω : Opens (H n)} {f : H n → ℂ}

open HolBundle HolBundle.Presentation
open KodairaEmbedding (Global ev evalFrame eval_good eval_zero_iff)
variable {X : Type} [TopologicalSpace X] {A : Atlas X} {L : HolBundle.Object A 1}
    (s : Global L) (h : L.data.Metric) (a b : L.data.Display) {x : X}

open Atlas Atlas.Potential Plurisubharmonic.PotentialCurrent
variable (hs : nondegenerate s)


open Bidegree Bidegree.MeasureCoefficients
open scoped TensorProduct

abbrev normalize : ℂ := (2 * (Real.pi : ℂ))⁻¹

def potential (Ω : Opens (H n)) (u : H n → ℝ) :=
  regular volume Ω (Hypersurface.lift u)

def dd (Ω : Opens (H n)) (u : H n → ℝ) := ddc (potential Ω u)

theorem dd_eq (Ω : Opens (H n)) (u : H n → ℝ) :
    dd Ω u = normalize • hessianCurrent Ω u := by
  rw [dd,ddc_identity,hessianCurrent,smul_smul,normalize,div_eq_inv_mul]
  rfl

theorem dd_exact (Ω : Opens (H n)) (u : H n → ℝ) :
    dd Ω u = Bidegree.d (currentDirection Ω)
      (Bidegree.dc (currentDirection Ω) (potential Ω u ⊗ₜ[ℂ] 1)) := rfl

def curvature : CoeffCurrent a.domain :=
  normalize • (SingularMetric.ofSmooth h).curvature a

theorem attached_current :
    normalize • (attached s h hs).curvature a = dd a.domain (realLog (equation s a)) := by
  rw [dd_eq,SingularMetric.curvature]
  exact congrArg (normalize • ·) (hessian_L1_congr ((attached s h hs).local_L1 a)
    (regular_equation s a hs).log_L1 (weight_ae s h a hs))

include hs in
theorem split :
    dd a.domain (realLog (equation s a)) =
      curvature h a + dd a.domain (logNorm s h ∘ a.e.symm) := by
  rw [← attached_current s h a hs,SingularMetric.curvature_decomposition,smul_add,curvature,dd_eq]
  rfl

theorem reference_curvature :
    curvature h a =
      normalize • matrixCurrent OneOne.singleRow
        (regularMatrix volume a.domain ((attached s h hs).background a)) := by
  exact congrArg (normalize • ·) ((attached s h hs).background_current a)

end ANNS.ChapterIII.ComplexGeometry.DivisorMetric
