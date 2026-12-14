module

public import ANNS.ChapterI.RadialDirac

/-! # Harmonic remainder after removing all zeros on a fixed compact set
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 200000
open Set Function Topology Filter
open scoped Classical

namespace ANNS.OneVariable

open InnerProductSpace MeasureTheory Real Metric
open scoped Topology ContDiff Laplacian
variable {U : Set ℂ} {u : ℂ → WithBot ℝ} {v : ℂ → ℝ} {c z w : ℂ} {r b R : ℝ}

namespace Radial
variable {a d t : ℝ}

variable {f : ℂ → ℂ} {p : ℂ} {S : Finset ℂ}

def weight (f : ℂ → ℂ) (w : ℂ) := (multiplicity f w : ℝ)

def poles (f : ℂ → ℂ) (S : Finset ℂ) (y : ℂ) :=
  ∑ w ∈ S,weight f w * logDist w y

def rest (f : ℂ → ℂ) (S : Finset ℂ) (y : ℂ) :=
  log (‖f y‖^2) - poles f S y

def fill (g : ℂ → ℝ) (z : ℂ) := limUnder (𝓝[≠] z) g

theorem fill_eq {g : ℂ → ℝ} (h : ContinuousAt g z) : fill g z = g z :=
  (h.continuousWithinAt (s := {z}ᶜ)).limUnder_eq

theorem fill_harmonic {g G : ℂ → ℝ} (h : g =ᶠ[𝓝[≠] z] G) (hG : HarmonicAt G z) :
    HarmonicAt (fill g) z := by
  suffices fill g =ᶠ[𝓝 z] G from (harmonicAt_congr_nhds this).mpr hG
  have he := eventually_nhdsWithin_iff.mp (show ∀ᶠ y in 𝓝[≠] z,g y = G y from h)
  filter_upwards [eventually_eventually_nhds.mpr he,hG.eventually] with x hx hg
  have e : g =ᶠ[𝓝[≠] x] G := by
    by_cases h' : x = z
    · subst x;exact h
    filter_upwards [hx.filter_mono nhdsWithin_le_nhds,
      (eventually_ne_nhds h').filter_mono nhdsWithin_le_nhds] with y hy hy' using hy hy'
  exact ((hg.1.continuousAt.continuousWithinAt (s := {x}ᶜ)).tendsto.congr' e.symm).limUnder_eq

theorem poles_harmonic (f : ℂ → ℂ) (h : z ∉ S) : HarmonicAt (poles f S) z := by
  induction S using Finset.induction_on with
  | empty =>
    rw [show poles f ∅ = fun _ ↦ 0 by ext y;simp [poles]]
    exact harmonicAt_const _
  | @insert w S hw ih =>
    simp only [Finset.mem_insert,not_or] at h
    have e : HarmonicAt (logDist w) z :=
      logSq_harmonic (f := fun y ↦ y-w) (by fun_prop) (sub_ne_zero.mpr h.1)
    rw [show poles f (insert w S) = weight f w • logDist w + poles f S by
      ext y; simp [poles,Finset.sum_insert hw]]
    exact e.const_smul.add (ih h.2)

theorem rest_harmonic (hf : AnalyticAt ℂ f z) (h : z ∉ S) (hn : f z ≠ 0) :
    HarmonicAt (rest f S) z :=
  (logSq_harmonic hf hn).sub (poles_harmonic f h)

theorem remove_poles (hf : AnalyticOnNhd ℂ f U) (hU : IsConnected U) (hp : p ∈ U) (hn : f p ≠ 0)
    (hz : z ∈ U) (h : f z = 0 → z ∈ S) : HarmonicAt (fill (rest f S)) z := by
  by_cases he : z ∈ S
  · obtain ⟨g,_,_,hg,_,hr⟩ := log_local_form hf hU.isPreconnected hp hn hz
    refine fill_harmonic (G := (fun y ↦ log (‖g y‖ ^ 2)) - poles f (S.erase z))
      ?_ (hg.sub (poles_harmonic f (Finset.notMem_erase _ _)))
    filter_upwards [hr] with y hy
    have eq := logSq_real f y
    rw [realPart,hy,WithBot.unbotD_coe] at eq
    have e : poles f S y = poles f (S.erase z) y + weight f z * logDist z y :=
      (Finset.sum_erase_add _ (fun w ↦ weight f w * logDist w y) he).symm
    rw [rest,e,← eq,Pi.sub_apply]
    simp only [weight,logDist,sqr]
    ring
  exact fill_harmonic EventuallyEq.rfl (rest_harmonic (hf _ hz) he (mt h he))

theorem decomposition {K : Set ℂ} (hf : AnalyticOnNhd ℂ f U) (hU : IsConnected U)
    (hp : p ∈ U) (hn : f p ≠ 0) (hs : K ⊆ U)
    (hz : ∀ z ∈ K,f z = 0 → z ∈ S) :
    ∃ g : ℂ → ℝ,HarmonicOnNhd g K ∧
      ∀ᵐ y ∂volume,y ∈ K → log (‖f y‖ ^ 2) = g y + poles f S y := by
  refine ⟨fill (rest f S),fun z h ↦ remove_poles hf hU hp hn (hs h) (hz z h),?_⟩
  have h : ∀ᵐ y ∂volume,y ∉ S := by
    rw [ae_iff]
    simpa using S.finite_toSet.measure_zero (μ := volume)
  filter_upwards [h] with y hy
  intro e
  rw [fill_eq (rest_harmonic (hf y (hs e)) hy (mt (hz y e) hy)).1.continuousAt,
    rest,sub_add_cancel]

end Radial

end ANNS.OneVariable
