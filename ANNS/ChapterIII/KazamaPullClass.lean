module

public import ANNS.ChapterIII.KazamaPullSection

/-! # ANNS III.2.198. The induced map on annular cocycles and the constant Laurent coefficient -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Kazama.Suspension.BaseCurve

set_option backward.defeqAttrib.useBackward true
open Set Filter Function Metric ANNS Topology
open scoped Topology
open ANNS.AnnularCauchy Oka.Cauchy
variable {U V : Opens ℂ} {r R s t ρ : ℝ} {u z w a : ℂ}
variable {F G : ℂ × ℂ → ℂ}
open ComplexGeometry ComplexTangent
variable (A : Windows a) {x y : ℂ × ℂ}
variable {C D : Set ℂ}
open ANNS.ChapterII.Ringed ComplexGeometry.AnalyticGeometry
variable (S : Slice a) {g : ℂ → ℂ}
open Oka.Transfer ANNS.ChapterIII.SectionTopology ANNS.ChapterIII.Bumping
open scoped ANNS.ChapterIII.SectionTopology
open ANNS.ChapterIII.Coherence
variable {P Q : Opens (Curve A)}
attribute [local instance] sheafModule
attribute [local instance] curveScalar
variable (hu : ‖u‖ = 1) {W L : Opens (Total A hu)}

def fromOverlap (U : Opens ℂ) : B A (bothOpen A) →ₗ[ℂ] sheafH A hu U 1 :=
  (connecting A hu U).comp (pullOverlap A hu U)

theorem overlap_kernel (U : Opens ℂ) :
    LinearMap.ker (connect A) ≤ LinearMap.ker (fromOverlap A hu U) :=
  fun s e => pull_kills A hu U s e

def onClasses (U : Opens ℂ) : curveH A 1 →ₗ[ℂ] sheafH A hu U 1 :=
  ((LinearMap.ker (connect A)).liftQ (fromOverlap A hu U) (overlap_kernel A hu U)).comp
    ((connect A).quotKerEquivOfSurjective (connect_onto A)).symm.toLinearMap

theorem onClasses_connect (U : Opens ℂ) (s : B A (bothOpen A)) :
    onClasses A hu U (connect A s) = connecting A hu U (pullOverlap A hu U s) := by
  have h := LinearMap.quotKerEquivOfSurjective_apply_mk _ (connect_onto A) s
  rw [← h]
  exact congrArg ((LinearMap.ker (connect A)).liftQ (fromOverlap A hu U)
    (overlap_kernel A hu U))
      (((connect A).quotKerEquivOfSurjective (connect_onto A)).symm_apply_apply _)

theorem seam_pull (b : ℂ) :
    overlaps A hu circular_star (pullOverlap A hu starPlane (seamB A b)) =
      (0,embed A.l A.h (constants b)) := by
  apply Prod.ext
  · apply band_ext
    intro x
    rw [read_mid]
    exact (pull_coord A hu (projection_both A hu starPlane) (seamB A b)
      (x:=x.val) (from_annulus A.mpos x.property.1) (mid_maps A hu starPlane x.property)
      (mid_mem A x.property.1)).trans (seamB_mid A b x.property.1)
  apply band_ext
  intro x
  rw [read_seam]
  change _ = readBand (embed A.l A.h (constants b)) x
  rw [read_embed,constant_value]
  exact (pull_coord A hu (projection_both A hu starPlane) (seamB A b)
    (x:=x.val) (from_annulus A.pos x.property.1) (seam_maps A hu circular_star x.property)
    (seam_mem A x.property.1)).trans (seamB_seam A b x.property.1)

theorem onClasses_scalar (b : ℂ) :
    onClasses A hu starPlane (curveClass A b) =
      representOne A hu circular_star (0,embed A.l A.h (constants b)) := by
  change onClasses A hu starPlane (connect A (seamB A b)) = _
  rw [onClasses_connect,← representOne_overlap A hu circular_star,seam_pull]

theorem onClasses_insert (b : ℂ) :
    let _ := oneTopology A hu circular_star
    sheafOne A hu circular_star (onClasses A hu starPlane (curveClass A b)) =
      Kazama.insert (circular_star hu) b := by
  let _ := oneTopology A hu circular_star
  rw [onClasses_scalar,← sheafOne_seam A hu circular_star (constants b),
    ContinuousLinearEquiv.apply_symm_apply]
  rfl

theorem onClasses_reduce (b : ℂ) :
    let _ := oneTopology A hu circular_star
    reduce (circular_star hu)
      (sheafOne A hu circular_star (onClasses A hu starPlane (curveClass A b))) = b := by
  let _ := oneTopology A hu circular_star
  exact (congrArg (reduce (circular_star hu)) (onClasses_insert A hu b)).trans
    (reduce_insert _ b)

end ANNS.ChapterIII.Kazama.Suspension.BaseCurve
