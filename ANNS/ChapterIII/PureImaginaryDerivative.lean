module

public import ANNS.ChapterIII.RealPluriharmonicSplit

/-! # ANNS III.2.77. A holomorphic function which is also antiholomorphic is locally constant. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 950000
namespace ANNS.ChapterIII.Pluriharmonic

open Complex ComplexTangent Wirtinger Levi Filter Set Metric
open scoped Topology ContDiff ComplexConjugate Classical

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {x y : E} {U V : Set E} {f g h : E → ℂ} {n : ℕ}

theorem zero_derivative (hf : AnalyticAt ℂ f x) (ha : AntiAt f x) : fderiv ℂ f x = 0 := by
  ext v
  exact (D_holomorphic hf.differentiableAt v).symm.trans (ha.zero v)

theorem constant_both (ho : IsOpen U) (hc : IsPreconnected U)
    (hf : AnalyticOnNhd ℂ f U) (ha : ∀ z ∈ U, AntiAt f z) (hx : x ∈ U) (hy : y ∈ U) :
    f x = f y :=
  ho.is_const_of_fderiv_eq_zero hc hf.differentiableOn
    (fun z hz ↦ zero_derivative (hf z hz) (ha z hz)) hx hy

theorem locally_constant (hf : AnalyticAt ℂ f x) (ha : AntiAt f x) :
    ∀ᶠ y in 𝓝 x, f y = f x := by
  have hb : AnalyticAt ℂ (fun z ↦ conj (f z)) x := ha
  obtain ⟨r,hr,he⟩ := Metric.mem_nhds_iff.mp
    (hf.eventually_analyticAt.and hb.eventually_analyticAt)
  filter_upwards [ball_mem_nhds x hr] with y hy
  exact constant_both isOpen_ball (convex_ball x r).isPreconnected
    (fun _ hz ↦ (he hz).1) (fun _ hz ↦ (he hz).2) hy (mem_ball_self hr)

theorem imaginary_conj {z : ℂ} (h : z.re = 0) : conj z = -z := by
  apply Complex.ext <;> simp [h]

theorem imaginary_constant (hf : AnalyticAt ℂ f x) (hz : ∀ᶠ y in 𝓝 x, (f y).re = 0) :
    ∀ᶠ y in 𝓝 x, f y = f x := by
  apply locally_constant hf
  exact hf.neg.congr (hz.mono fun _ h ↦ (imaginary_conj h).symm)

end ANNS.ChapterIII.Pluriharmonic
