module

public import ANNS.ChapterI.OpenFormPullback
public import ANNS.ChapterI.OpenDeRhamCohomology
public import ANNS.ChapterI.NonnegativeCohomologyEquiv

/-! # Differential forms under diffeomorphisms of open domains

The coordinate change is only required to be smooth on its source and its
inverse on its target. Pullback uses the actual Frechet derivative and
extension by zero outside the relevant open domain.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Topology TopologicalSpace
open scoped ContDiff

namespace ANNS.LocalDiffeomorphism

variable {E V F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
    (e : OpenPartialHomeomorph E V)

def source : Opens E := ⟨e.source,e.open_source⟩
def target : Opens V := ⟨e.target,e.open_target⟩

variable (he : ContDiffOn ℝ ∞ e e.source) (hi : ContDiffOn ℝ ∞ e.symm e.target)

def openPullback (p : ℕ) : OpenDeRham.Space (F := F) (target e) p →ₗ[ℂ]
    OpenDeRham.Space (F := F) (source e) p :=
  OpenEuclideanForms.pullback (source e) (target e) e he e.mapsTo

theorem openPullback_apply (p : ℕ) (η : OpenDeRham.Space (F := F) (target e) p)
    {x : E} (hx : x ∈ e.source) :
    openPullback e he p η x=(η (e x)).compContinuousLinearMap (fderiv ℝ e x) :=
  OpenEuclideanForms.pullback_apply (source e) (target e) e he e.mapsTo η hx

theorem openPullback_d (p : ℕ) (η : OpenDeRham.Space (F := F) (target e) p) :
    openPullback e he (p+1) (OpenDeRham.d (target e) p η)=
      OpenDeRham.d (source e) p (openPullback e he p η) :=
  (OpenEuclideanForms.pullback_d (source e) (target e) e he e.mapsTo η).symm

omit [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F] in
include he hi in
theorem derivative_inverse {y : V} (hy : y ∈ e.target) :
    (fderiv ℝ e (e.symm y)).comp (fderiv ℝ e.symm y)=ContinuousLinearMap.id ℝ V := by
  have hlocal : (e : E → V) ∘ (e.symm : V → E)=ᶠ[𝓝 y] id := by
    filter_upwards [e.open_target.mem_nhds hy] with z hz
    exact e.right_inv hz
  have h := fderiv_comp y
    ((he.contDiffAt (e.open_source.mem_nhds (e.map_target hy))).differentiableAt (by simp))
    ((hi.contDiffAt (e.open_target.mem_nhds hy)).differentiableAt (by simp))
  rw [hlocal.fderiv_eq] at h
  simpa only [fderiv_id] using h.symm

theorem openPullback_inverse (p : ℕ) (η : OpenDeRham.Space (F := F) (target e) p) :
    openPullback e.symm hi p (openPullback e he p η)=η := by
  apply OpenEuclideanForms.ext_of_eqOn (target e)
  intro y hy
  rw [openPullback_apply e.symm hi p _ hy,openPullback_apply e he p η (e.map_target hy)]
  apply ContinuousAlternatingMap.ext
  intro v
  change η (e (e.symm y)) (fun i ↦ fderiv ℝ e (e.symm y) (fderiv ℝ e.symm y (v i)))=η y v
  rw [e.right_inv hy]
  congr 1
  funext i
  exact congrArg (fun L : V →L[ℝ] V ↦ L (v i)) (derivative_inverse e he hi hy)

def openEquiv (p : ℕ) : OpenDeRham.Space (F := F) (target e) p ≃ₗ[ℂ]
    OpenDeRham.Space (F := F) (source e) p :=
  { openPullback e he p with
    invFun := openPullback e.symm hi p
    left_inv := openPullback_inverse e he hi p
    right_inv := openPullback_inverse e.symm hi he p }

def openCohomologyEquiv (p : ℕ) : OpenDeRham.Cohomology (F := F) (target e) p ≃ₗ[ℂ]
    OpenDeRham.Cohomology (F := F) (source e) p :=
  NonnegativeCohomology.cohomologyEquiv
    (OpenDeRham.d (F := F) (target e)) (fun _ ↦ OpenEuclideanForms.d_square (target e))
    (OpenDeRham.d (F := F) (source e)) (fun _ ↦ OpenEuclideanForms.d_square (source e))
    (openEquiv (F := F) e he hi) (openPullback_d e he) p

end ANNS.LocalDiffeomorphism
