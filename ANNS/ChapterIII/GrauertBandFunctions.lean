module

public import ANNS.ChapterIII.GrauertLevelFunctions
public import Mathlib.Analysis.Analytic.IsolatedZeros

/-! # ANNS III.2.190. All sections of the structure sheaf over the skew band are constant -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1720000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.GrauertTorus

open ComplexTangent ComplexGeometry Set Filter Function ANNS
open scoped Topology ContDiff
local instance : Fact (0 < (1:ℝ)) := ⟨by norm_num⟩
variable {θ a b c : ℝ}

open ANNS.ChapterII.Ringed

theorem frequent_vertical {g : ℂ → ℂ} (r : ℝ)
    (h : ∀ z : ℂ, z.re = r → g z = g r) :
    ∃ᶠ z in 𝓝[≠] (r:ℂ), g z = g r := by
  by_contra u
  have b := not_frequently.mp u
  rw [eventually_nhdsWithin_iff] at b
  let v : ℝ → ℂ := fun s => (r:ℂ) + Complex.I * s
  have hv : Tendsto v (𝓝[>] 0) (𝓝 (r:ℂ)) := by
    have t : Continuous v := by unfold v;fun_prop
    simpa [v] using (t.continuousAt (x:=0)).continuousWithinAt (s:=Ioi 0) |>.tendsto
  obtain ⟨s,hs,j⟩ := ((show ∀ᶠ s in 𝓝[>] (0:ℝ), 0 < s from self_mem_nhdsWithin).and (hv.eventually b)).exists
  have l : 0 < s := hs
  have e : v s ≠ (r:ℂ) := by
    intro k
    have y := congrArg Complex.im k
    simp [v] at y
    exact l.ne' y
  exact j e (h _ (by simp [v]))

theorem band_constant {f : T → ℂ} (i : Irrational θ) (p : a < b)
    (h : ∀ x ∈ band a b, (torusAtlas θ).Good f x) :
    ∃ v : ℂ, ∀ x ∈ band a b, f x = v := by
  let D := {z : ℂ | z.re ∈ Ioo a b}
  let g := fun z => f (leaf θ z 0)
  have r : Convex ℝ D := (convex_Ioo a b).linear_preimage Complex.reCLM.toLinearMap
  have j : AnalyticOnNhd ℂ g D := by
    intro z hz
    have m := (good_iff θ f (pair z 0)).mp (h _ (level_in_band hz (leaf_zero θ z 0)))
    exact m.comp (f:=fun u => pair u 0) (pair_holo' z 0)
  have u (t : ℝ) (ht : t ∈ Ioo a b) : ∀ x ∈ level t, f x = g t := by
    obtain ⟨v,w⟩ := level_constant (f:=f) (c:=t) i (fun y hy => h _ (level_in_band ht hy))
    exact fun x hx => (w _ hx).trans (w _ (leaf_zero θ t 0)).symm
  obtain ⟨t,ht⟩ := Set.nonempty_Ioo.mpr p
  have d : EqOn g (fun _ => g t) D := by
    refine j.eqOn_of_preconnected_of_frequently_eq analyticOnNhd_const r.isPreconnected
      (show (t:ℂ) ∈ D from ht) (frequent_vertical t ?_)
    intro z hz
    exact u t ht (leaf θ z 0) ((leaf_zero θ z 0).trans (congrArg ((↑) : ℝ → Circle) hz))
  refine ⟨g t,?_⟩
  rintro x ⟨s,hs,k⟩
  exact (u s hs x k.symm).trans (d (show (s:ℂ) ∈ D from hs))

theorem section_eq (i : Irrational θ) (p : a < b) (s : (torusAtlas θ).Ring (band a b)) :
    ∃ v : ℂ, s = constants (torusAtlas θ).object.space (torusAtlas θ).object.scalar
      (band a b) v := by
  obtain ⟨v,h⟩ := band_constant (f:=Atlas.extend (A:=torusAtlas θ) s) i p
    (fun _ j => Atlas.extend_good s j)
  refine ⟨v,Subtype.ext (funext fun z => ?_)⟩
  have j := (Atlas.extend_eq s z).symm.trans (h _ z.property)
  rw [← Atlas.value,← Atlas.value,(torusAtlas θ).object.value_const]
  exact (Atlas.value _ _).trans j

end ANNS.ChapterIII.GrauertTorus
