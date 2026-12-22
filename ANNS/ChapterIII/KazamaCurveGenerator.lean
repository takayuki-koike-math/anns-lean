module

public import ANNS.ChapterIII.KazamaCurveSections

/-! # ANNS III.2.198. The section equal to zero on the middle and one at the seam -/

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

theorem both_mem (hz : z ∈ (commonSlice A).D) : q A z ∈ bothOpen A := by
  rw [bothOpen_eq]
  exact in_area A _ hz

theorem mid_mem (hz : z ∈ annulus A.m A.M) : q A z ∈ bothOpen A :=
  both_mem A (Or.inl hz)

theorem seam_mem (hz : z ∈ annulus A.l A.h) : q A z ∈ bothOpen A :=
  both_mem A (Or.inr hz)

theorem ext_both {s t : B A (bothOpen A)}
    (h : ∀ z, ∀ hz : z ∈ annulus A.m A.M,
      valAt A s ⟨q A z,mid_mem A hz⟩ = valAt A t ⟨q A z,mid_mem A hz⟩)
    (j : ∀ z, ∀ hz : z ∈ annulus A.l A.h,
      valAt A s ⟨q A z,seam_mem A hz⟩ = valAt A t ⟨q A z,seam_mem A hz⟩) : s = t := by
  apply extB
  rintro ⟨v,hv⟩
  have k : v ∈ area A (commonSlice A) := (bothOpen_eq A) ▸ hv
  obtain ⟨z,hz|hz,rfl⟩ := k
  · exact h z hz
  exact j z hz

def indicator (z : ℂ) : ℂ := if z ∈ annulus A.m A.M then 0 else 1

theorem indicator_mid (hz : z ∈ annulus A.m A.M) : indicator A z = 0 := ite_eq_left hz
theorem indicator_seam (hz : z ∈ annulus A.l A.h) : indicator A z = 1 :=
  ite_eq_right (fun h => (A.gap.trans h.1).not_ge hz.2.le)

theorem indicator_hol : AnalyticOnNhd ℂ (indicator A) (commonSlice A).D := by
  rintro z (h|h)
  · apply (show AnalyticAt ℂ (fun _ : ℂ => (0:ℂ)) z from analyticAt_const).congr
    filter_upwards [(annulus_open _ _).eventually_mem h] with w hw
    exact (indicator_mid A hw).symm
  apply (show AnalyticAt ℂ (fun _ : ℂ => (1:ℂ)) z from analyticAt_const).congr
  filter_upwards [(annulus_open _ _).eventually_mem h] with w hw
  exact (indicator_seam A hw).symm

def seamUnit : B A (bothOpen A) :=
  rst (curveModule A) (bothOpen_eq A).le (formB A (commonSlice A) (indicator_hol A))

theorem seamUnit_at (hz : z ∈ (commonSlice A).D) :
    valAt A (seamUnit A) ⟨q A z,both_mem A hz⟩ = indicator A z :=
  formB_at A (commonSlice A) (indicator_hol A) hz

def seamB : ℂ →ₗ[ℂ] B A (bothOpen A) := LinearMap.toSpanSingleton ℂ _ (seamUnit A)

theorem seamB_apply (t : ℂ) : seamB A t = t • seamUnit A := rfl

theorem seamB_mid (t : ℂ) (hz : z ∈ annulus A.m A.M) :
    valAt A (seamB A t) ⟨q A z,mid_mem A hz⟩ = 0 := by
  rw [seamB_apply,valAt_smul,seamUnit_at A (Or.inl hz),indicator_mid A hz,mul_zero]

theorem seamB_seam (t : ℂ) (hz : z ∈ annulus A.l A.h) :
    valAt A (seamB A t) ⟨q A z,seam_mem A hz⟩ = t := by
  rw [seamB_apply,valAt_smul,seamUnit_at A (Or.inr hz),indicator_seam A hz,mul_one]

def curveClass : ℂ →ₗ[ℂ] curveH A 1 := (connect A).comp (seamB A)

end ANNS.ChapterIII.Kazama.Suspension.BaseCurve
