module

public import ANNS.ChapterIII.PluriharmonicSummands

/-! # ANNS III.2.77. Local decomposition and automatic smoothness on a complex vector space. -/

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

def Splits (U : Set E) (f : E → ℂ) : Prop :=
  ∃ g h : E → ℂ, AnalyticOnNhd ℂ g U ∧ (∀ z ∈ U, AntiAt h z) ∧ EqOn f (g+h) U

def RealPart (U : Set E) (u : E → ℝ) : Prop :=
  ∃ g : E → ℂ, AnalyticOnNhd ℂ g U ∧ ∀ z ∈ U, u z = (g z).re

theorem Splits.primitive (hs : Splits U f) (ho : IsOpen U) : ∃ g, Primitive U f g := by
  obtain ⟨g,h,hg,hh,he⟩ := hs
  exact ⟨g,fun z hz ↦ sum_derivative (hg z hz) (hh z hz) (he.eventuallyEq_of_mem (ho.mem_nhds hz))⟩

theorem Splits.onSet (hs : Splits U f) (ho : IsOpen U) : On U f := by
  obtain ⟨g,h,hg,hh,he⟩ := hs
  exact fun z hz ↦ ((holomorphic (hg z hz)).add (antiholomorphic (hh z hz))).congr
    (he.eventuallyEq_of_mem (ho.mem_nhds hz)).symm

theorem Splits.smooth (hs : Splits U f) (ho : IsOpen U) {z : E} (hz : z ∈ U) :
    ContDiffAt ℝ ∞ f z := by
  obtain ⟨g,h,hg,hh,he⟩ := hs
  have hd : ContDiffAt ℝ ∞ g z := (hg z hz).contDiffAt.restrict_scalars ℝ
  exact (hd.add (hh z hz).smooth).congr_of_eventuallyEq (he.eventuallyEq_of_mem (ho.mem_nhds hz))

theorem Primitive.splits [FiniteDimensional ℂ E] (h : Primitive U f g) (ho : IsOpen U)
    (hf : ∀ z ∈ U, DifferentiableAt ℝ f z) : Splits U f :=
  ⟨g,f-g,h.analytic ho,h.remainder ho hf,fun _ _ ↦ by simp⟩

theorem On.splits [FiniteDimensional ℂ E] (h : On U f) (ho : IsOpen U) (hc : Convex ℝ U) :
    Splits U f := by
  obtain ⟨_,hg⟩ := h.primitive ho hc
  exact hg.splits ho (fun z hz ↦ (h z hz).1.differentiableAt (by norm_num))

theorem On.local_split [FiniteDimensional ℂ E] (h : On U f) (ho : IsOpen U) (hx : x ∈ U) :
    ∃ r > 0, ball x r ⊆ U ∧ Splits (ball x r) f := by
  obtain ⟨r,hr,e⟩ := Metric.isOpen_iff.mp ho x hx
  exact ⟨r,hr,e,On.splits (fun _ hz ↦ h _ (e hz)) isOpen_ball (convex_ball x r)⟩

theorem On.smooth [FiniteDimensional ℂ E] (h : On U f) (ho : IsOpen U) :
    ContDiffOn ℝ ∞ f U := by
  intro z hz
  obtain ⟨_,hr,_,hs⟩ := h.local_split ho hz
  exact (hs.smooth isOpen_ball (mem_ball_self hr)).contDiffWithinAt

end ANNS.ChapterIII.Pluriharmonic
