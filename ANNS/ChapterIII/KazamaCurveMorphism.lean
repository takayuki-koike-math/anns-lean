module

public import ANNS.ChapterIII.KazamaCurveCover
public import ANNS.ChapterIII.AtlasMorphism

/-! # ANNS III.2.198. Projection as a morphism of locally ringed spaces and the zero section -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1180000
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
variable (hu : ‖u‖ = 1)

def projectionMorphism : (atlas A hu).object ⟶ (curveAtlas A).object :=
  Atlas.morphism (projection_regular A hu)

theorem projectionMorphism_base (v : Total A hu) :
    ANNS.ChapterII.Ringed.Functions.base (projectionMorphism A hu) v = projection A hu v := rfl

theorem restricted_regular (U : Opens ℂ) :
    (restrictedAtlas A hu U).Regular (curveAtlas A) (fun v => projection A hu v.val) :=
  (projection_regular A hu).comp ((atlas A hu).open_embedding (domain A hu U)).immersion.regular

def restrictedMorphism (U : Opens ℂ) : (restrictedAtlas A hu U).object ⟶ (curveAtlas A).object :=
  Atlas.morphism (restricted_regular A hu U)

theorem restrictedMorphism_base (v : domain A hu U) :
    ANNS.ChapterII.Ringed.Functions.base (restrictedMorphism A hu U) v = projection A hu v.val := rfl

theorem restrictedMorphism_apply (hx : x ∈ upstairs) (h : π A hu x ∈ domain A hu U) :
    ANNS.ChapterII.Ringed.Functions.base (restrictedMorphism A hu U) ⟨π A hu x,h⟩ = q A x.1 :=
  projection_apply A hu hx

def zeroIn (v : Curve A) : Total A hu := π A hu ((q_repr A v).choose,0)

theorem zeroIn_apply (hz : z ≠ 0) : zeroIn A hu (q A z) = π A hu (z,0) := by
  let w := (q_repr A (q A z)).choose
  have j := (q_repr A (q A z)).choose_spec
  have p : w ≠ 0 := norm_pos_iff.mp (A.hpos.trans_le j.1)
  obtain ⟨n,e⟩ := (q_fibres A hz p).mp j.2.2.symm
  exact ((π_fibres A hu (x:=(z,0)) (y:=(w,0)) hz p).mpr
    ⟨n,Prod.ext e (mul_zero _)⟩).symm

theorem project_zero (v : Curve A) : projection A hu (zeroIn A hu v) = v := by
  obtain ⟨z,i,_,rfl⟩ := q_repr A v
  have p : z ≠ 0 := norm_pos_iff.mp (A.hpos.trans_le i)
  rw [zeroIn_apply A hu p]
  exact projection_apply A hu (x:=(z,0)) p

theorem range_zeroIn : range (zeroIn A hu) = centre A hu := by
  ext v
  constructor
  · rintro ⟨b,rfl⟩
    obtain ⟨z,i,_,rfl⟩ := q_repr A b
    have p : z ≠ 0 := norm_pos_iff.mp (A.hpos.trans_le i)
    rw [zeroIn_apply A hu p]
    exact (at_centre A hu (x:=(z,0)) p).mpr rfl
  intro h
  obtain ⟨⟨z,w⟩,i,_,rfl⟩ := representative A hu v
  have p : z ≠ 0 := norm_pos_iff.mp (A.hpos.trans_le i)
  have j : w = 0 := (at_centre A hu (x:=(z,w)) p).mp h
  subst w
  exact ⟨q A z,zeroIn_apply A hu p⟩

theorem zeroIn_cont : Continuous (zeroIn A hu) := by
  apply (q_openQuotient A).isQuotientMap.continuous_iff.mpr
  have m : Continuous (fun z : starPlane => π A hu (z.val,0)) :=
    (π_cont A hu).comp_continuous (continuous_subtypeVal.prodMk continuous_const)
      (fun z => star_mem.mp z.property)
  exact m.congr fun z => (zeroIn_apply A hu (star_mem.mp z.property)).symm

theorem zeroIn_regular : (curveAtlas A).Regular (atlas A hu) (zeroIn A hu) := by
  intro v
  obtain ⟨z,i,_,rfl⟩ := q_repr A v
  let B := atlas A hu
  let p := zeroIn A hu (q A z)
  have hz : z ≠ 0 := norm_pos_iff.mp (A.hpos.trans_le i)
  apply (Atlas.regularAt_iff (B.admits_chart p) (B.mem p)).mpr
  refine ⟨(zeroIn_cont A hu).continuousAt,Atlas.good_pi.mp ?_⟩
  apply (q_good A ((B.chart p).e ∘ zeroIn A hu) hz).mpr
  have b : B.Good (B.chart p).e (π A hu (z,0)) := by
    rw [← zeroIn_apply A hu hz]
    exact Atlas.good_chart (B.admits_chart p) (B.mem p)
  have e := (good_iff A hu _ (x:=(z,0)) hz).mp b
  let f := fun w : ℂ => (w,(0:ℂ))
  have k : AnalyticAt ℂ f z := analyticAt_id.prod analyticAt_const
  have j : AnalyticAt ℂ ((B.chart p).e ∘ π A hu) (f z) := e
  apply (j.comp k).congr
  filter_upwards [starPlane.isOpen.eventually_mem (star_mem.mpr hz)] with w hw
  exact congrArg (B.chart p).e (zeroIn_apply A hu (star_mem.mp hw)).symm

def zeroMorphism : (curveAtlas A).object ⟶ (atlas A hu).object :=
  Atlas.morphism (zeroIn_regular A hu)

theorem section_identity : zeroMorphism A hu ≫ projectionMorphism A hu = 𝟙 _ :=
  ANNS.ChapterII.Ringed.Functions.morphism_ext (TopCat.ext (project_zero A hu))

end ANNS.ChapterIII.Kazama.Suspension.BaseCurve
