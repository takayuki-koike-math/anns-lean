module

public import ANNS.ChapterIII.BoundaryNormal
public import ANNS.ChapterIII.HypersurfaceNormal

/-! # ANNS III.2.148. Recovering the specified side from the normal graph of III.1.14 -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1650000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Cartan.Boundary.Supporting

open Filter Metric Set ComplexTangent Hypersurface Defining NormalCoordinates
open scoped ContDiff Topology Matrix ComplexOrder
variable {m : ℕ} {x : H (m+1)} {Ω : Opens (H (m+1))} {ρ : H (m+1) → ℝ}
variable {r : Fin m → ℝ} {R : Base m → ℝ} {A : Adapted ρ x r}

theorem vertical_sign (h : Side Ω ρ x) (A : Adapted ρ x r) :
    ∀ᶠ p : (Base m × ℝ) × (Base m × ℝ) in 𝓝 (0,0),
      p.1.1 = p.2.1 → A.equation p.2 = 0 →
      (A.equation p.1 < 0 ↔ p.2.2 < p.1.2) := by
  have a := A.equation_smooth h.smooth
  have b := a.hasStrictFDerivAt (a.differentiableAt (by norm_num)).hasFDerivAt (by norm_num)
  filter_upwards [b.isLittleO.def (show (0:ℝ) < 1/2 by norm_num)] with p hp e k
  rw [k,sub_zero,A.equation_deriv h.smooth,Prod.norm_def] at hp
  simp only [Prod.fst_sub,Prod.snd_sub,e,sub_self,norm_zero,Real.norm_eq_abs,
    max_eq_right (abs_nonneg (p.1.2 - p.2.2))] at hp
  by_cases j : p.2.2 < p.1.2
  · rw [abs_of_pos (sub_pos.mpr j)] at hp
    exact iff_of_true (by linarith [(abs_le.mp hp).2]) j
  · rw [abs_of_nonpos (sub_nonpos.mpr (le_of_not_gt j))] at hp
    exact iff_of_false (by linarith [(abs_le.mp hp).1]) j

def graphHeight (r : Fin m → ℝ) (R : Base m → ℝ) (v : Base m) := model r v + R v

theorem signed_graph (h : Side Ω ρ x)
    (j : Formula103 (frontier (Ω : Set (H (m+1)))) ρ x r A.chart R) :
    ∀ᶠ w in 𝓝 0, A.chart w ∈ Ω ↔ graphHeight r R (base m w) < height m w := by
  let p := (base m).prod (height m)
  let q (w : H (m+1)) := (base m w,graphHeight r R (base m w))
  have k : Tendsto A.chart (𝓝 0) (𝓝 x) := by
    simpa only [A.chart_zero] using (A.chart_smooth (k := 2) 0).continuousAt.tendsto
  have a : Tendsto p (𝓝 0) (𝓝 0) := by simpa using p.continuous.tendsto 0
  have d : ContinuousAt (graphHeight r R) 0 :=
    (model_smooth (k := 2) r).continuous.continuousAt.add j.smooth.continuousAt
  have u : Tendsto (base m) (𝓝 0) (𝓝 0) := by simpa using (base m).continuous.tendsto 0
  have b : Tendsto q (𝓝 0) (𝓝 0) := by
    have l : graphHeight r R 0 = 0 := by simp [graphHeight,model,j.vanishes.1]
    simpa only [q,l,Prod.mk_zero_zero,Function.comp_def] using u.prodMk_nhds (d.tendsto.comp u)
  have c : Tendsto (fun w => assemble m (q w)) (𝓝 0) (𝓝 0) := by
    simpa [Function.comp_def] using ((assemble m).continuous.tendsto 0).comp b
  filter_upwards [(a.prodMk_nhds b).eventually (vertical_sign h A),
    k.eventually h.sign,c.eventually j.graph,(k.comp c).eventually h.defines.zeroSet]
    with w hy hw hg hz
  have v : A.chart (assemble m (q w)) ∈ frontier (Ω : Set (H (m+1))) := by
    apply hg.mpr
    rw [height_assemble,base_assemble]
    rfl
  have y : A.equation (base m w,height m w) < 0 ↔ graphHeight r R (base m w) < height m w :=
    hy rfl (hz.mp v)
  rw [hw]
  simpa only [Adapted.equation,Function.comp_apply,assemble_split] using y

end ANNS.ChapterIII.Cartan.Boundary.Supporting


