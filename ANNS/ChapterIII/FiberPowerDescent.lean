module

public import ANNS.ChapterIII.FiberPowerImage

/-! # ANNS III.2.205. Holomorphic descent through the power map, including its branch value -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1850000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.FiberExpansion.Laurent

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5400
open Set Function Metric Filter ANNS.AnnularCauchy Oka.Cauchy
open scoped Real Topology
variable {R S r ρ : ℝ} {u w z : ℂ} {n k : ℤ} {f g : ℂ → ℂ}
open Kazama Kazama.Suspension
variable {A D : Opens ℂ} {s : ℝ} {b : Bool}
variable {m : ℕ}

theorem continuous_of_pull (hm : 0 < m) (h : ContinuousAt (fun z => g (z^m)) w) :
    ContinuousAt g (w^m) := by
  change Tendsto g (𝓝 ((fun z : ℂ => z^m) w)) (𝓝 (g (w^m)))
  rw [← (power_open hm).map_nhds_eq (continuousAt_id.pow m),tendsto_map'_iff]
  exact h

theorem differentiable_of_pull (hm : 0 < m) (h : DifferentiableAt ℂ (fun z => g (z^m)) w)
    (hw : w ≠ 0) : DifferentiableAt ℂ g (w^m) := by
  have d := hasStrictDerivAt_pow m w
  have e : (m:ℂ) * w^(m-1) ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.mpr hm.ne') (pow_ne_zero _ hw)
  let L := HasStrictDerivAt.localInverse _ _ _ d e
  have q : L (w^m) = w := (d.eventually_left_inverse e).self_of_nhds
  have hf : DifferentiableAt ℂ (fun z => g (z^m)) (L (w^m)) := by rwa [q]
  apply (hf.comp (w^m) (d.to_localInverse e).hasDerivAt.differentiableAt).congr_of_eventuallyEq
  filter_upwards [d.eventually_right_inverse e] with z hz
  exact congrArg g hz.symm

theorem descend_regular (hm : 0 < m) (h : AnalyticOnNhd ℂ (fun z => g (z^m)) A) :
    AnalyticOnNhd ℂ g (powerImage A hm) := by
  have e : DifferentiableOn ℂ g ((powerImage A hm : Set ℂ) \ {0}) := by
    rintro _ ⟨⟨w,hw,rfl⟩,p⟩
    have q : w ≠ 0 := by
      intro l
      apply p
      exact show w^m = 0 by rw [l,zero_pow hm.ne']
    exact (differentiable_of_pull hm (h _ hw).differentiableAt q).differentiableWithinAt
  apply DifferentiableOn.analyticOnNhd _ (powerImage A hm).isOpen
  by_cases hz : (0:ℂ) ∈ powerImage A hm
  · apply (Complex.differentiableOn_compl_singleton_and_continuousAt_iff
      ((powerImage A hm).isOpen.mem_nhds hz)).mp
    refine ⟨e,?_⟩
    obtain ⟨w,hw,he⟩ := hz
    change w^m = (0:ℂ) at he
    rw [← he]
    exact continuous_of_pull hm (h w hw).continuousAt
  exact e.mono (fun _ k => ⟨k,fun a => hz ((mem_singleton_iff.mp a) ▸ k)⟩)

theorem descend (hm : 0 < m) (hf : AnalyticOnNhd ℂ f A)
    (he : ∀ w ∈ A, ∀ z ∈ A, w^m = z^m → f w = f z) :
    ∃ g : ℂ → ℂ, AnalyticOnNhd ℂ g (powerImage A hm) ∧ ∀ z ∈ A, g (z^m) = f z := by
  let g (y : ℂ) := if h : y ∈ powerImage A hm then f (Exists.choose h) else 0
  have e (z : ℂ) (hz : z ∈ A) : g (z^m) = f z := by
    have h := power_mem hm hz
    unfold g
    rw [dite_eq_left h]
    exact he _ h.choose_spec.1 _ hz h.choose_spec.2
  refine ⟨g,descend_regular hm ?_,e⟩
  intro z hz
  apply (hf z hz).congr
  filter_upwards [A.isOpen.mem_nhds hz] with y hy
  exact (e y hy).symm

end ANNS.ChapterIII.FiberExpansion.Laurent

