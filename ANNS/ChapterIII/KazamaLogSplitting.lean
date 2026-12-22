module

public import ANNS.ChapterIII.KazamaPluriObstruction
public import ANNS.ChapterIII.LogNormBranch
public import ANNS.ChapterIII.AtlasPluriharmonicAlgebra

/-! # ANNS III.2.203. Splitting a constant seam with the logarithm of the base radius -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Kazama.Suspension.Punctured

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
open OpenModel
set_option maxRecDepth 5700

open ANNS.ChapterIII.Pluriharmonic.Punctured (logNorm logNorm_pluri)

def coordinate (C : Cell a) (v : M A hu) : ℂ := ((parametrization A hu C).symm v.val).1

theorem coordinate_good (C : Cell a) (v : M A hu) (h : v.val ∈ region A hu C) :
    (model A hu).Good (coordinate A hu C) v :=
  (Atlas.good_open (A:=atlas A hu) (w:=Prod.fst ∘ (parametrization A hu C).symm)
    (fun _ => rfl)).mpr (regular_from_chart A hu C (F:=Prod.fst) (fun _ _ => analyticAt_fst) _ h)

theorem coordinate_at (C : Cell a) (hx : x ∈ C.D) (v : M A hu) (h : π A hu x = v.val) :
    coordinate A hu C v = x.1 := by
  unfold coordinate
  rw [← h]
  exact congrArg Prod.fst ((parametrization A hu C).left_inv hx)

def radiusLog (C : Cell a) (b : ℂ) : M A hu → ℂ :=
  (b / logNorm a) • (logNorm ∘ coordinate A hu C)

theorem radiusLog_pluri (C : Cell a) (b : ℂ) :
    (model A hu).PluriharmonicOn (radiusLog A hu C b) (inside (M A hu) (region A hu C)) := by
  intro v hv
  have p : coordinate A hu C v ≠ 0 := C.sub (chartPoint_mem A hu C ⟨v.val,hv⟩)
  let B := model A hu
  obtain ⟨W,hvW,o,e,g⟩ := Pluriharmonic.Punctured.branch_near p
  let f := Pluriharmonic.Punctured.branch (coordinate A hu C v)
  have t : AnalyticAt ℂ (coordinate A hu C ∘ (B.chart v).e.symm) ((B.chart v).e v) :=
    coordinate_good A hu C v hv
  have k : AnalyticAt ℂ f ((coordinate A hu C ∘ (B.chart v).e.symm) ((B.chart v).e v)) := by
    rw [comp_apply,(B.chart v).e.left_inv (B.mem v)]
    exact e _ hvW
  have u : B.Good (f ∘ coordinate A hu C) v := k.comp t
  refine Atlas.PluriharmonicAt.smul _ (u.real_pluri.congr ?_)
  filter_upwards [(coordinate_good A hu C v hv).continuousAt.eventually
    (o.eventually_mem hvW)] with y hy
  exact congrArg Complex.ofReal (g _ hy).symm

theorem radiusLog_at (C : Cell a) (b : ℂ) (hx : x ∈ C.D)
    (v : M A hu) (h : π A hu x = v.val) :
    radiusLog A hu C b v = b / logNorm a * logNorm x.1 :=
  congrArg (fun z => b / logNorm a * logNorm z) (coordinate_at A hu C hx v h)

include A in
theorem logNorm_nonzero : logNorm a ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (Real.log_pos A.large).ne'

include A in
theorem logNorm_diff (b : ℂ) (hz : z ≠ 0) :
    b / logNorm a * logNorm (a*z) - b / logNorm a * logNorm z = b := by
  have j : logNorm (a*z) = logNorm a + logNorm z := by
    unfold logNorm
    rw [norm_mul,Real.log_mul (norm_ne_zero_iff.mpr A.nz) (norm_ne_zero_iff.mpr hz),
      Complex.ofReal_add]
  rw [j,mul_add,add_sub_cancel_right,div_mul_cancel₀ _ (logNorm_nonzero A)]

end ANNS.ChapterIII.Kazama.Suspension.Punctured


