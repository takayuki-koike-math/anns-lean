module

public import ANNS.ChapterIII.KazamaEulerSeam
public import ANNS.ChapterIII.KazamaCurveHOne

/-! # ANNS III.2.203. Reducing the gluing defect to a locally constant seam -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1650000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Kazama.Suspension

set_option backward.defeqAttrib.useBackward true
open Set Filter Function Metric ANNS Topology
open scoped Topology
open ANNS.AnnularCauchy Oka.Cauchy
variable {U V : Opens ℂ} {r R s t ρ : ℝ} {u z w a : ℂ}
variable {F G : ℂ × ℂ → ℂ}
open ComplexGeometry ComplexTangent
variable (A : Windows a) (hu : ‖u‖ = 1) {x y : ℂ × ℂ}
open ANNS.ChapterII.Ringed ComplexGeometry.AnalyticGeometry
open Oka.Transfer ANNS.ChapterIII.SectionTopology ANNS.ChapterIII.Bumping
open scoped ANNS.ChapterIII.SectionTopology
variable {W L : Opens (Total A hu)}
variable (c : Circular U)
open ANNS.ChapterIII.Coherence
attribute [local instance] sheafModule

theorem seam_mid (f : Space starPlane) (hx : x ∈ patch starPlane A.m A.M) :
    before A hu (seamOperator A hu f) x = 0 := by
  rw [before_eq A hu _ (mid_maps A hu starPlane hx)]
  exact (read_mid A hu circular_star (seamOperator A hu f) ⟨x,hx⟩).symm.trans
    (by rw [seam_read];rfl)

theorem seam_val (f : Space starPlane) (hx : x ∈ patch starPlane A.l A.h) :
    before A hu (seamOperator A hu f) x = Euler.writeFn f x.2 := by
  rw [before_eq A hu _ (seam_maps A hu circular_star hx)]
  refine (read_seam A hu circular_star (seamOperator A hu f) ⟨x,hx⟩).symm.trans ?_
  rw [seam_read]
  change readBand (embed A.l A.h f) ⟨x,hx⟩ = _
  rw [read_embed]
  exact (extend_eq _ hx.2).symm

theorem seam_constant_near (b : ℂ) (v : Total A hu) (hv : v ∈ intersection A hu starPlane) :
    let s := Atlas.extend (asRing A hu (seamOperator A hu (constants b)))
    ∀ᶠ y in 𝓝 v, s y = s v := by
  let t := seamOperator A hu (constants b)
  have k : v ∈ region A hu (joint A starPlane) := (intersection_eq A hu circular_star) ▸ hv
  obtain ⟨x,(h|h),rfl⟩ := k
  · have o := π_open A hu (patch_open starPlane A.m A.M)
      (fun y hy => (joint A starPlane).sub (Or.inl hy))
    filter_upwards [o.eventually_mem (mem_image_of_mem _ h)] with y hy
    obtain ⟨z,hz,rfl⟩ := hy
    exact (seam_mid A hu (constants b) hz).trans (seam_mid A hu (constants b) h).symm
  have e {z : ℂ × ℂ} (hz : z ∈ patch starPlane A.l A.h) : before A hu t z = b :=
    (seam_val A hu (constants b) hz).trans
      ((extend_eq _ hz.2).trans (constant_value b _))
  have o := π_open A hu (patch_open starPlane A.l A.h)
    (fun y hy => (joint A starPlane).sub (Or.inr hy))
  filter_upwards [o.eventually_mem (mem_image_of_mem _ h)] with y hy
  obtain ⟨z,hz,rfl⟩ := hy
  exact (e hz).trans (e h).symm

open BaseCurve
attribute [local instance] curveScalar

theorem reduce_to_seam (d : Bound u) (s : O A hu (intersection A hu starPlane)) :
    ∃ (t : chartPair A hu starPlane) (b : ℂ),
      s = boundary A hu starPlane t + seamOperator A hu (constants b) := by
  let _ := curveTopology A
  let _ := oneTopology A hu circular_star
  obtain ⟨x,hx⟩ := (classesEquiv A hu d).surjective (connecting A hu starPlane s)
  obtain ⟨b,rfl⟩ := (curveBasis A).surjective x
  have h : connecting A hu starPlane s =
      connecting A hu starPlane (seamOperator A hu (constants b)) :=
    hx.symm.trans ((classesEquiv_apply A hu d _).trans (onClasses_scalar A hu b))
  have j : s - seamOperator A hu (constants b) ∈ LinearMap.range (boundary A hu starPlane) := by
    rw [connecting_kernel,LinearMap.mem_ker,map_sub,h,sub_self]
  obtain ⟨t,ht⟩ := j
  exact ⟨t,b,(sub_eq_iff_eq_add.mp ht.symm)⟩

end ANNS.ChapterIII.Kazama.Suspension

