module

public import ANNS.ChapterIII.OpenManifoldComplete
public import ANNS.ChapterIII.OhsawaBoundedTrace
public import ANNS.ChapterIII.HermitianRiemannianMetric

/-! # ANNS III.2.193(i). The given Hermitian metric in the real charts used by Greene–Wu. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3100000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Ohsawa.Hartogs

open ComplexTangent ComplexGeometry Filter Set Bundle Bornology Manifold
open QConvexity.RealModel OneOne
open Fundamental.Metric
open scoped ContDiff Manifold Topology Bundle InnerProductSpace ComplexOrder ComplexConjugate
set_option synthInstance.maxHeartbeats 430000
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4800
set_option backward.defeqAttrib.useBackward true
variable {n : ℕ} {X : Type} [TopologicalSpace X] {A : Atlas X} {b : A.Pure n}
local notation "T" => 𝓘(ℝ,R n)

theorem model_velocity (b : A.Pure n) (p q z : X)
    (hz : z ∈ (b.coord p).source ∩ (b.coord q).source) (v : R n) :
    letI := charted b
    letI := real b
    (E n).symm (tangentCoordChange T p q z v) = b.velocity p q z ((E n).symm v) := by
  let := charted b
  let := real b
  rw [tangentCoordChange_def,modelWithCornersSelf_coe,range_id,fderivWithin_univ]
  let t := (b.coord p).symm.trans (b.coord q)
  have a : AnalyticAt ℂ t ((E n).symm (coord b p z)) := by
    change AnalyticAt ℂ t ((E n).symm (E n (b.coord p z)))
    rw [ContinuousLinearEquiv.symm_apply_apply]
    exact b.analytic hz
  have h := ((E n).hasFDerivAt.comp _
    (a.differentiableAt.hasFDerivAt.restrictScalars ℝ)).comp
      (coord b p z) (E n).symm.hasFDerivAt
  change (E n).symm (fderiv ℝ (((E n) ∘ t) ∘ (E n).symm) (coord b p z) v) = _
  rw [h.fderiv]
  change (E n).symm (E n (fderiv ℂ t ((E n).symm (E n (b.coord p z))) ((E n).symm v))) = _
  rw [ContinuousLinearEquiv.symm_apply_apply,ContinuousLinearEquiv.symm_apply_apply]
  rfl

def convertPair (n : ℕ) :
    (H n →L[ℝ] H n →L[ℝ] ℝ) ≃L[ℝ] R n →L[ℝ] R n →L[ℝ] ℝ :=
  (E n).arrowCongr ((E n).arrowCongr (ContinuousLinearEquiv.refl ℝ ℝ))

variable (g : Fundamental.Metric b)

def modelPair (x : X) :
    letI := charted b
    V n x →L[ℝ] V n x →L[ℝ] ℝ :=
  let := charted b
  let e := (E n).trans (tangentSpaceCastModel T x).symm
  e.arrowCongr (e.arrowCongr (ContinuousLinearEquiv.refl ℝ ℝ)) (realMatrix (g.val x))

theorem model_inner (p y : X) (hy : y ∈ (b.coord p).source) :
    letI := charted b
    letI := real b
    let e := (trivializationAt (R n) (V n) p).symmL ℝ y
    ∀ u v, modelPair g y (e u) (e v) =
      convertPair n (realMatrix (b.matrixIn g.val (b.coord p) (b.coord p y))) u v := by
  let := charted b
  let := real b
  intro e u v
  unfold e
  have t : y ∈ (chartAt (R n) p).source := hy
  rw [TangentBundle.symmL_trivializationAt_eq_core t]
  change OneOne.g (g.val y) ((E n).symm (tangentCoordChange T p y y u))
    ((E n).symm (tangentCoordChange T p y y v)) =
    OneOne.g (b.matrixIn g.val (b.coord p) (b.coord p y)) ((E n).symm u) ((E n).symm v)
  rw [model_velocity b p y y ⟨hy,b.mem y⟩,model_velocity b p y y ⟨hy,b.mem y⟩,
    Atlas.Pure.matrixIn,Atlas.Pure.toPoint,(b.coord p).left_inv hy,g_eq,g_eq,h_pull,
    ← b.velocity_matrix,← b.velocity_matrix]

end ANNS.ChapterIII.Ohsawa.Hartogs


