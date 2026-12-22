module

public import ANNS.ChapterIII.KazamaLimitMap
public import ANNS.ChapterIII.HartogsProduct
public import Oka.Family

/-! # ANNS III.2.199. The Cauchy projections on an annulus, with a holomorphic fibre parameter -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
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

abbrev Regular (U : Opens ℂ) (r R : ℝ) (F : ℂ × ℂ → ℂ) :=
  AnalyticOnNhd ℂ F (annulus r R ×ˢ (U : Set ℂ))

abbrev Inside (U : Opens ℂ) (R : ℝ) (F : ℂ × ℂ → ℂ) :=
  AnalyticOnNhd ℂ F (ball 0 R ×ˢ (U : Set ℂ))

def slice (F : ℂ × ℂ → ℂ) (w z : ℂ) := F (z,w)

theorem hol_slice (hf : Regular U r R F) (hw : w ∈ U) :
    DifferentiableOn ℂ (slice F w) (annulus r R) :=
  hf.differentiableOn.comp (differentiable_id.prodMk (differentiable_const w)).differentiableOn
    (fun _ hz => ⟨hz,hw⟩)

theorem parameter (hf : Regular U r R F) (h : ρ ∈ Ioo r R)
    (p : 0 < ρ) (hz : ‖z‖ ≠ ρ) :
    AnalyticOnNhd ℂ (fun w => cauchy (slice F w) ρ z) U := by
  let S := sphere (0:ℂ) ρ
  have a (x : S) : x.val ∈ annulus r R := by
    have e := mem_sphere_zero_iff_norm.mp x.property
    exact ⟨h.1.trans_eq e.symm,e.trans_lt h.2⟩
  have k (x : S) : x.val - z ≠ 0 := sub_ne_zero.mpr fun e =>
    hz (e ▸ mem_sphere_zero_iff_norm.mp x.property)
  let H (w : ℂ) (x : S) := (x.val - z)⁻¹ * F (x.val,w)
  obtain ⟨g,hg,eg⟩ := Families.lift (families ℂ) U.isOpen H (by
    have c : ContinuousOn (fun v : ℂ × S => (v.2.val-z)⁻¹) (U ×ˢ univ) :=
      ((continuous_subtypeVal.comp continuous_snd).sub continuous_const).continuousOn.inv₀
        (fun v _ => k v.2)
    exact c.mul (hf.continuousOn.comp ((continuous_subtypeVal.comp continuous_snd).prodMk
      continuous_fst).continuousOn (fun v hv => ⟨a v.2,hv.1⟩))) (fun x =>
      (differentiableOn_const _).mul (hf.differentiableOn.comp
        ((differentiable_const _).prodMk differentiable_id).differentiableOn
        (fun _ hw => ⟨a x,hw⟩)))
  intro w hw
  let L := circleFunctional 0 ρ p.le
  apply ((show AnalyticAt ℂ (fun _ : ℂ => (2 * (Real.pi:ℂ) * Complex.I)⁻¹) w
    from analyticAt_const).mul ((L.analyticAt _).comp (hg w hw))).congr
  filter_upwards [U.isOpen.eventually_mem hw] with v hv
  unfold cauchy
  exact congrArg (fun y : ℂ => (2 * (Real.pi:ℂ) * Complex.I)⁻¹ * y)
    (circleFunctional_eq 0 ρ p.le (g v) (fun x => (x-z)⁻¹ • slice F v x)
      (fun x hx => eg v hv ⟨x,hx⟩))

def plus (r R : ℝ) (F : ℂ × ℂ → ℂ) (v : ℂ × ℂ) :=
  AnnularCauchy.inner r R (slice F v.2) v.1

def minus (r R : ℝ) (F : ℂ × ℂ → ℂ) (v : ℂ × ℂ) :=
  outer r R (slice F v.2) v.1

def average (r R : ℝ) (F : ℂ × ℂ → ℂ) (w : ℂ) := plus r R F (0,w)

theorem average_eq (hf : Regular U r R F) (p : 0 < r) (h : r < R)
    (j : ρ ∈ Ioo r R) (hw : w ∈ U) :
    average r R F w = cauchy (slice F w) ρ 0 :=
  inner_eq p h (hol_slice hf hw) j (mem_ball_self (p.trans j.1))

end ANNS.ChapterIII.Kazama.Suspension

