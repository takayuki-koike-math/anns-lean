module

public import ANNS.ChapterIII.RealPluriharmonicSplit

/-! # ANNS III.2.79. Analytic pullback and basic operations on antiholomorphic summands. -/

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

theorem AntiAt.congr (h : AntiAt f x) (e : f =ᶠ[𝓝 x] g) : AntiAt g x :=
  AnalyticAt.congr h (e.mono fun _ he ↦ congrArg (starRingEnd ℂ) he)

theorem AntiAt.sub (hf : AntiAt f x) (hg : AntiAt g x) : AntiAt (f-g) x := by
  unfold AntiAt at *
  exact (hf.sub hg).congr (Filter.Eventually.of_forall fun z ↦
    (map_sub (starRingEnd ℂ) (f z) (g z)).symm)

theorem AntiAt.mul_left (c : ℂ) (hf : AntiAt f x) : AntiAt (fun y ↦ c * f y) x := by
  unfold AntiAt at *
  exact ((show AnalyticAt ℂ (fun _ ↦ conj c) x from analyticAt_const).mul hf).congr
    (Filter.Eventually.of_forall fun z ↦ (map_mul (starRingEnd ℂ) c (f z)).symm)

variable {B : Type} [NormedAddCommGroup B] [NormedSpace ℂ B]
    {F : B → E} {b : B} {W : Set B}

theorem AntiAt.comp (hf : AntiAt f (F b)) (hF : AnalyticAt ℂ F b) : AntiAt (f ∘ F) b :=
  (show AnalyticAt ℂ (fun z ↦ conj (f z)) (F b) from hf).comp hF

theorem On.pull [FiniteDimensional ℂ E] (hf : On U f) (ho : IsOpen U)
    (hF : AnalyticOnNhd ℂ F W) (hm : MapsTo F W U) : On W (f ∘ F) := by
  intro x hx
  obtain ⟨r,hr,_,g,k,hg,hk,he⟩ := hf.local_split ho (hm hx)
  have hw := mem_ball_self (x := F x) hr
  apply ((holomorphic ((hg _ hw).comp (hF x hx))).add
    (antiholomorphic ((hk _ hw).comp (hF x hx)))).congr
  exact ((hF x hx).continuousAt.eventually (he.symm.eventuallyEq_of_mem (ball_mem_nhds _ hr)))

theorem Splits.pull (hs : Splits U f) (hF : AnalyticOnNhd ℂ F W) (hm : MapsTo F W U) :
    Splits W (f ∘ F) := by
  obtain ⟨g,k,hg,hk,he⟩ := hs
  exact ⟨g ∘ F,k ∘ F,fun z hz ↦ (hg _ (hm hz)).comp (hF z hz),
    fun z hz ↦ (hk _ (hm hz)).comp (hF z hz),fun _ hz ↦ he (hm hz)⟩

end ANNS.ChapterIII.Pluriharmonic
