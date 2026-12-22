module

public import ANNS.ChapterIII.PluriharmonicSplit

/-! # ANNS III.2.77. Real parts, their half primitives, and the full complex-valued statement on convex domains. -/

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

variable {u : E → ℝ}

theorem Splits.real_part (hs : Splits U f) : RealPart U (fun z ↦ (f z).re) := by
  obtain ⟨g,h,hg,hh,he⟩ := hs
  refine ⟨g + (fun z ↦ conj (h z)),fun z hz ↦ (hg z hz).add (hh z hz),?_⟩
  intro z hz
  dsimp only
  rw [he hz]
  simp

theorem Splits.real (hs : Splits U (fun z ↦ (u z : ℂ))) : RealPart U u := hs.real_part

theorem RealPart.splits (hr : RealPart U u) : Splits U (fun z ↦ (u z : ℂ)) := by
  obtain ⟨g,hg,he⟩ := hr
  let a := (2:ℂ)⁻¹ • g
  have ha : AnalyticOnNhd ℂ a U := fun z hz ↦ analyticAt_const.mul (hg z hz)
  refine ⟨a,(fun z ↦ conj (a z)),ha,?_,?_⟩
  · intro z hz
    unfold AntiAt
    simpa only [starRingEnd_self_apply] using ha z hz
  intro z hz
  dsimp only
  rw [he z hz,← real_part]
  have h₂ : conj (2:ℂ) = 2 := by simpa only [ofReal_ofNat] using conj_ofReal 2
  simp [a,mul_add,smul_eq_mul,h₂]

theorem half_primitive (ho : IsOpen U) (hg : AnalyticOnNhd ℂ g U)
    (he : ∀ z ∈ U, u z = (g z).re) :
    Primitive U (fun z ↦ (u z : ℂ)) ((2:ℂ)⁻¹ • g) := by
  let a := (2:ℂ)⁻¹ • g
  intro z hz
  have ha : AnalyticAt ℂ a z := analyticAt_const.mul (hg z hz)
  apply sum_derivative ha (h := fun z ↦ conj (a z))
  · unfold AntiAt
    simpa only [starRingEnd_self_apply] using ha
  filter_upwards [ho.mem_nhds hz] with y hy
  rw [he y hy,← real_part]
  have h₂ : conj (2:ℂ) = 2 := by simpa only [ofReal_ofNat] using conj_ofReal 2
  simp [a,mul_add,smul_eq_mul,h₂]

variable [FiniteDimensional ℂ E]

theorem convex_complex (ho : IsOpen U) (hc : Convex ℝ U) :
    On U f ↔ Splits U f := ⟨fun h ↦ h.splits ho hc,fun h ↦ h.onSet ho⟩

theorem convex_real (ho : IsOpen U) (hc : Convex ℝ U) :
    On U (fun z ↦ (u z : ℂ)) ↔ RealPart U u :=
  ⟨fun h ↦ (h.splits ho hc).real,fun h ↦ h.splits.onSet ho⟩

theorem exact_iff_real (ho : IsOpen U) (hu : On U (fun z ↦ (u z : ℂ))) :
    (∃ g, Primitive U (fun z ↦ (u z : ℂ)) g) ↔ RealPart U u := by
  refine ⟨?_,fun h ↦ h.splits.primitive ho⟩
  rintro ⟨_,hg⟩
  exact (hg.splits ho (fun z hz ↦ (hu z hz).1.differentiableAt (by simp))).real

end ANNS.ChapterIII.Pluriharmonic
