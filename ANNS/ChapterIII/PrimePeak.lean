module

public import ANNS.ChapterIII.ProjectionPeakPropagation
public import ANNS.ChapterIII.ParameterCentre
public import Oka.ThirdInduction

/-! # ANNS III.2.90. Local constancy on a prime analytic germ via a finite parametrization and monotone smooth approximation. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 210000
namespace ANNS.ChapterIII.Plurisubharmonic.Maximum

open ANNS.OneVariable Real Metric MeasureTheory Filter Set
open scoped Topology ContDiff Classical

open ComplexTangent ComplexGeometry

variable {n m : ℕ} {U : Set (H n)} {f : H n → WithBot ℝ} {G : H n → ℝ}
    {D : Set ℂ} {z : ℂ} {ε r : ℝ} {γ : ℂ → H n}

open Parametrization Oka.FiniteMap

variable {Z : Set (H n)} {π₀ : H n → H m} {W : Set (H m)}
    {d : H m → ℂ} {b : ℂ → H m} {q : ℕ}

open Oka Oka.Second Oka.Third

theorem prime_zero (hZ : AnalyticSetAt Z 0) (hz : 0 ∈ Z) (hr : (ideal Z 0).IsPrime)
    (hu : IsOpen U) (h0 : 0 ∈ U) (hp : Psh U f)
    (hm : ∀ᶠ y in 𝓝 (0 : H n),y ∈ Z → f y ≤ f 0) :
    ∀ᶠ y in 𝓝 (0 : H n),y ∈ Z → f y = f 0 := by
  obtain ⟨V,ho,hv,hvu,F,hc,hg,hd,he⟩ := Mollifier.decreasing_approximation hp hu h0
  obtain ⟨m,_,_,hD,he'⟩ := Oka.Third.parametrization hZ hz
  have hdim := (dimension_of_germ he').trans (dominant_dimension hD)
  obtain ⟨L,d,q,ha,hn,_,hs⟩ := theorem_2_43 hZ hz hr hdim
  obtain ⟨r,s,hr',_,hs',_,hi,P⟩ := hs _ (hm.and (ho.eventually_mem hv)) 1 zero_lt_one
  have hw : disc m r ∈ 𝓝 (0 : H m) := ball_mem_nhds _ hr'
  have h := projected_peak P hw ha hn ho (hp.mono hvu)
    (fun _ hy ↦ (hi hy.2).2) (fun _ hy ↦ (hi hy.2).1 hy.1)
    (fun j ↦ (hc j).continuousOn) hg hd he
  filter_upwards [(box_open L r s).mem_nhds (box_mem L hr' hs')] with z hy hz'
  exact h _ ⟨hz',hy⟩

theorem prime_at {x : H n} (hZ : AnalyticSetAt Z x) (hz : x ∈ Z)
    (hr : (ideal Z x).IsPrime) (hu : IsOpen U) (hx : x ∈ U) (hp : Psh U f)
    (hm : ∀ᶠ y in 𝓝 x,y ∈ Z → f y ≤ f x) :
    ∀ᶠ y in 𝓝 x,y ∈ Z → f y = f x := by
  let τ (z : H n) := z + x
  have hτ : IsOpen (τ ⁻¹' U) := hu.preimage (continuous_id.add continuous_const)
  have h0 : τ 0 = x := zero_add x
  have hf : Psh (τ ⁻¹' U) (f ∘ τ) := proposition_2_83 hp hu hτ
    (fun _ _ ↦ analyticAt_id.add analyticAt_const) fun _ h ↦ h
  rw [eventually_center x] at hm ⊢
  rw [← centered_ideal] at hr
  have h' := prime_zero (centered_analytic hZ) (by simpa [centered] using hz) hr
    hτ (show τ 0 ∈ U by rwa [h0]) hf (by simpa only [Function.comp_apply,centered,mem_preimage,τ,zero_add] using hm)
  simpa only [Function.comp_apply,centered,mem_preimage,τ,zero_add] using h'

end ANNS.ChapterIII.Plurisubharmonic.Maximum
