module

public import ANNS.ChapterIII.BundleChartIntegral
public import ANNS.ChapterIII.SmoothFunctionAction
public import ANNS.ChapterIII.NonnegativePartition

/-! # ANNS III.2.105. Smooth manifold weights in the local ring of each display -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {n m k : ℕ}

namespace HolBundle

open Atlas Function Matrix Bundle GeometricDescent
open scoped CousinData.Vector Bundle

variable {A : Atlas X} {x : X} {r s t : ℕ}

variable {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    [TopologicalSpace (TotalSpace (H r) V)]

namespace Presentation

variable (P : Presentation A V r)

open Bidegree Bidegree.WithFrame
open scoped TensorProduct

variable {U T R : Opens X} {p q : ℕ}

open Bidegree.WithFrame.Connection Bidegree.FiberHodge OneOne
open scoped ComplexOrder ComplexConjugate

variable {P} {b : A.Pure n} (g : Fundamental.Metric b)

namespace Hodge

variable (P) (U : Opens X)


variable {P U}
open Atlas.Pure

theorem smooth_on_chart (b : A.Pure n) {f : X → ℝ}
    (hf : letI := b.charted; ContMDiff 𝓘(ℝ,H n) 𝓘(ℝ,ℝ) ∞ f)
    {c : OpenPartialHomeomorph X (H m)} (hc : A.Admits ⟨m,c⟩) {z : H m} (hz : z ∈ c.target) :
    ContDiffAt ℝ ∞ (f ∘ c.symm) z := by
  have hd := dim_target hc hz b
  subst m
  let := b.charted
  let p := c.symm z
  have ht := (_root_.contMDiffAt_iff.mp (hf p)).2
  rw [modelWithCornersSelf_coe,range_id,contDiffWithinAt_univ] at ht
  change ContDiffAt ℝ ∞ (f ∘ (b.coord p).symm) (b.coord p p) at ht
  have h : z ∈ (between c (b.coord p)).source := ⟨hz,b.mem p⟩
  have ha := (Atlas.Pure.transition hc (b.admitted p)).forward _ h
  have hr := ht.comp z (ha.contDiffAt.restrict_scalars ℝ)
  apply hr.congr_of_eventuallyEq
  filter_upwards [(between c (b.coord p)).open_source.mem_nhds h] with y hy
  exact congrArg f ((b.coord p).left_inv hy.2).symm

theorem smooth_weight (P : Presentation A V r) (b : A.Pure n) {f : X → ℝ}
    (hf : letI := b.charted; ContMDiff 𝓘(ℝ,H n) 𝓘(ℝ,ℝ) ∞ f) :
    P.SmoothOn ⊤ (fun y ↦ (f y : ℂ)) := by
  intro a z hz
  exact (Complex.ofRealCLM.contDiff.contDiffAt.comp z
    (smooth_on_chart b hf a.val.admitted hz.1)).contDiffWithinAt

def scale (α : P.BaseForm U) {f : X → ℂ} (hf : P.SmoothOn U f) : P.BaseForm U where
  val a := hf.form.val a * α.val a
  change a c ha hc h := by
    rw [map_mul,← hf.form.change a c ha hc h,← α.change a c ha hc h]

theorem scale_apply (α : P.BaseForm U) {f : X → ℂ} (hf : P.SmoothOn U f)
    (a : P.Inside U) {z : H a.val.dim} (hz : z ∈ a.val.domain) :
    Bidegree.evaluate a.val.domain z ((scale α hf).val a) =
      f (a.val.e.symm z) • Bidegree.evaluate a.val.domain z (α.val a) := by
  rw [scale,wedge_eval,SmoothOn.form,scalar_eval,hf.read_eq a hz,smul_mul_assoc,one_mul]

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
