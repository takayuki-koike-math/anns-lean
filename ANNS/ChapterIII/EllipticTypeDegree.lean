module

public import ANNS.ChapterIII.EllipticBiholoFrame

/-! # ANNS v1.2 p.517, III.2.178. Canonical degree on the original elliptic curve and coefficient on its cover -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6400
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 260000

open Set Filter
open scoped Topology Classical ComplexConjugate
namespace ANNS.ChapterIII.ComplexGeometry.EllipticDifferential

open TopologicalSpace Atlas HolBundle HolBundle.Presentation
open ComplexTangent Tangent Bidegree Bidegree.WithFrame Bidegree.WithFrame.Connection
open scoped ContDiff ComplexOrder

open CanonicalCoordinates KodairaEmbedding
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {A : Atlas X} {B : Atlas Y}
    (b : A.Pure 1)


open ANNS.ChapterII ANNS.ChapterII.Ringed
open AnalyticGeometry AnalyticGeometry.CurveIndex
attribute [local instance] CurveIndex.carrierCompact

open FiberExpansion.Elliptic

variable (Λ : Submodule ℤ ℂ) [DiscreteTopology Λ]

variable (e : A.Biholo (FiberExpansion.Elliptic.model Λ))

/-- The projection to the given curve X. -/
def planeMap : ℂ → X := e.e.symm ∘ project Λ

theorem covers : IsCoveringMap (planeMap Λ e) := by
  have hq : IsCoveringMap (project Λ) := by
    rw [show project Λ = QuotientAddGroup.mk (s:=Λ.toAddSubgroup) from funext (project_mk Λ)]
    exact (Λ.toAddSubgroup.isAddQuotientCoveringMap_of_comm
      (isDiscrete_iff_discreteTopology.mpr inferInstance)).isCoveringMap
  exact hq.homeomorph_comp e.symm.toHomeomorph

theorem local_coefficient (i : X) {x : X} (hx : x ∈ (torusChart Λ e i).source) :
    evalFrame (canonical b) (CanonicalCoordinates.frame b (admits Λ e i)) x
      (onCurveForm b Λ e) = 1 :=
  coefficient b _ _ _ (torus_translations Λ e) i hx

theorem coordinate_deriv (i : X) {z : ℂ} (hz : planeMap Λ e z ∈ (torusChart Λ e i).source) :
    HasDerivAt (fun w : ℂ ↦ torusChart Λ e i (planeMap Λ e w) 0) 1 z := by
  have ht : e.e (planeMap Λ e z) ∈ (coord Λ (e.e i)).source := hz.2
  have he (w : ℂ) : e.e (planeMap Λ e w) = project Λ w := e.e.apply_symm_apply _
  rw [he] at ht
  refine (parameter_deriv Λ (e.e i) ht).congr_of_eventuallyEq ?_
  exact Eventually.of_forall fun w ↦ congrArg (fun x ↦ coord Λ (e.e i) x 0) (he w)

theorem curve_pullback (i : X) {z : ℂ} (hz : planeMap Λ e z ∈ (torusChart Λ e i).source) :
    evalFrame (canonical b) (CanonicalCoordinates.frame b (admits Λ e i))
      (planeMap Λ e z) (onCurveForm b Λ e) *
      deriv (fun w : ℂ ↦ torusChart Λ e i (planeMap Λ e w) 0) z = 1 := by
  rw [local_coefficient b Λ e i hz,(coordinate_deriv Λ e i hz).deriv,one_mul]

variable [T2Space X] [SecondCountableTopology X] [CompactSpace X] [ConnectedSpace X]

include e in
theorem onCurve_degree : algebraicDegree b (canonicalClass b) = 0 ∧ genus A = 1 :=
  degree_of_frame b (onCurve b Λ e)

theorem elliptic_case :
    (∀ x, ev (canonical b) x (onCurveForm b Λ e) ≠ 0) ∧ canonicalClass b = 0 ∧
      algebraicDegree b (canonicalClass b) = 0 ∧ genus A = 1 :=
  ⟨onCurve_nonzero b Λ e,class_of_frame b (onCurve b Λ e),onCurve_degree b Λ e⟩

end ANNS.ChapterIII.ComplexGeometry.EllipticDifferential
