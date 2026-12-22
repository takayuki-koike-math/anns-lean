module

public import ANNS.ChapterIII.KazamaCurveGenerator

/-! # ANNS III.2.198. Reducing a cocycle on the base to its scalar seam class -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1120000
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

def liftBoth (s : B A (bothOpen A)) (x : ℂ × ℂ) : ℂ := Atlas.extend (readRing A s) (q A x.1)

theorem liftBoth_at (s : B A (bothOpen A)) (h : q A z ∈ bothOpen A) (w : ℂ) :
    liftBoth A s (z,w) = valAt A s ⟨q A z,h⟩ :=
  Atlas.extend_eq (readRing A s) ⟨q A z,h⟩

theorem liftBoth_reg (s : B A (bothOpen A)) (i : annulus r R ⊆ (commonSlice A).D) :
    Regular starPlane r R (liftBoth A s) := by
  intro x hx
  have k := i hx.1
  exact ((q_good A _ ((commonSlice A).nz k)).mp
    (Atlas.extend_good (readRing A s) (both_mem A k))).comp analyticAt_fst

theorem freeze (h : Regular starPlane r R F) :
    AnalyticOnNhd ℂ (fun z => F (z,1)) (annulus r R) := by
  intro z hz
  let f := fun w : ℂ => (w,(1:ℂ))
  have b : AnalyticAt ℂ F (f z) := h _ ⟨hz,star_mem.mpr one_ne_zero⟩
  exact b.comp (show AnalyticAt ℂ f z from analyticAt_id.prod analyticAt_const)

theorem split_base (s : B A (bothOpen A)) :
    ∃ t : ℂ, ∃ f : pairB A, bd A f = s - seamB A t := by
  have m := liftBoth_reg A s (r:=A.m) (R:=A.M) subset_union_left
  have n := liftBoth_reg A s (r:=A.l) (R:=A.h) subset_union_right
  obtain ⟨L,T,i,j,k,e⟩ := coboundary A circular_star unit_norm m n
  let l := formB A (leftSlice A) (freeze i)
  let b := formB A (rightSlice A) (freeze j)
  let t := average A.l A.h (liftBoth A s) 1 - average A.m A.M (liftBoth A s) 1
  refine ⟨t,(l,b),ext_both A ?_ ?_⟩
  · intro z hz
    have u : z ∈ (leftSlice A).D := ⟨A.lm.trans hz.1,hz.2⟩
    have v : z ∈ (rightSlice A).D := ⟨hz.1,hz.2.trans A.max_lt_top⟩
    rw [bd_val,valAt_sub,seamB_mid A t hz,sub_zero]
    exact (congrArg₂ (· - ·) (formB_at A _ (freeze j) v) (formB_at A _ (freeze i) u)).trans
      ((k z hz 1 (star_mem.mpr one_ne_zero)).trans (liftBoth_at A s (mid_mem A hz) 1))
  intro z hz
  have u : z ∈ (leftSlice A).D := ⟨hz.1,hz.2.trans A.below⟩
  have v : a*z ∈ (rightSlice A).D := A.shift_seam hz
  have w : q A z = q A (a*z) := by
    simpa only [zpow_one] using (q_iter A 1 ((leftSlice A).nz u)).symm
  have h := e z hz 1 (star_mem.mpr one_ne_zero)
  rw [one_mul,liftBoth_at A s (seam_mem A hz)] at h
  rw [bd_val,valAt_sub,seamB_seam A t hz]
  exact (congrArg₂ (· - ·)
    ((congrArg (valAt A b) (Subtype.ext w)).trans (formB_at A _ (freeze j) v))
    (formB_at A _ (freeze i) u)).trans h

theorem curveClass_onto : Surjective (curveClass A) := by
  intro x
  obtain ⟨s,rfl⟩ := connect_onto A x
  obtain ⟨t,f,h⟩ := split_base A s
  have e : s - seamB A t ∈ LinearMap.ker (connect A) :=
    (connect_kernel A) ▸ (show s - seamB A t ∈ LinearMap.range (bd A) from ⟨f,h⟩)
  rw [LinearMap.mem_ker,map_sub,sub_eq_zero] at e
  exact ⟨t,e.symm⟩

end ANNS.ChapterIII.Kazama.Suspension.BaseCurve
