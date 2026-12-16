module

public import Oka.Slope
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-! Integration over a segment, with holomorphic dependence on arbitrary parameters. -/

@[expose] public section
noncomputable section
open Set Filter
open scoped Topology ContDiff Classical
namespace Oka.Cartan
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
open Metric Complex



open MeasureTheory

theorem tube {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {K : Set Y} {x : X} (hK : IsCompact K) {P : X → Y → Prop}
    (h : ∀ y ∈ K, ∀ᶠ z in 𝓝 (x,y), P z.1 z.2) :
    ∀ᶠ u in 𝓝 x, ∀ y ∈ K, P u y := by
  obtain ⟨U,W,hU,_,hs,ht,huw⟩ := generalized_tube_lemma
    (isCompact_singleton (x := x)) hK (isOpen_interior (s := {z : X × Y | P z.1 z.2}))
      (by rintro ⟨u,v⟩ ⟨rfl : u = x,hv⟩; exact mem_interior_iff_mem_nhds.mpr (h v hv))
  filter_upwards [hU.mem_nhds (hs (mem_singleton x))] with u hu y hy
  exact interior_subset (huw (a := (u,y)) ⟨hu,ht hy⟩)

def segment {a b : ℝ} (h : a ≤ b) : C(Icc a b, ℂ) →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun f => ∫ t in a..b, f (projIcc a b h t)
      map_add' := by
        intro f g
        exact intervalIntegral.integral_add
          ((f.continuous.comp continuous_projIcc).intervalIntegrable _ _)
          ((g.continuous.comp continuous_projIcc).intervalIntegrable _ _)
      map_smul' := by
        intro c f
        exact intervalIntegral.integral_const_mul c (fun t => f (projIcc a b h t)) }
    |b-a| (fun f => by
      rw [mul_comm]
      exact intervalIntegral.norm_integral_le_of_norm_le_const
        (fun t _ => ContinuousMap.norm_coe_le_norm f _))

variable {a b : ℝ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
  [FiniteDimensional ℂ V] {p : V}

theorem analytic_integral (h : a ≤ b) (F : V × ℂ → ℂ)
    (hF : ∀ t ∈ Icc a b, AnalyticAt ℂ F (p,(t : ℂ))) :
    AnalyticAt ℂ (fun x => ∫ t : ℝ in a..b, F (x,t)) p := by
  have ht : ∀ᶠ x in 𝓝 p, ∀ t ∈ Icc a b, AnalyticAt ℂ F (x,(t : ℂ)) := by
    apply tube isCompact_Icc
    intro t ht
    exact (continuous_fst.prodMk (continuous_ofReal.comp continuous_snd)).continuousAt.tendsto.eventually
      (hF t ht).eventually_analyticAt
  obtain ⟨U,ha,ho,hp⟩ := _root_.mem_nhds_iff.mp ht
  let f : V → Icc a b → ℂ := fun x t => F (x,t.val)
  have hc : ContinuousOn (fun q : V × Icc a b => f q.1 q.2) (U ×ˢ univ) := by
    intro q hq
    let ψ := fun y : V × Icc a b => (y.1, (y.2.val : ℂ))
    have hh : Continuous ψ := continuous_fst.prodMk (continuous_ofReal.comp
      (continuous_subtypeVal.comp continuous_snd))
    exact (ContinuousAt.comp (f := ψ) (ha hq.1 q.2 q.2.property).continuousAt
      hh.continuousAt).continuousWithinAt
  have hd (t : Icc a b) : DifferentiableOn ℂ (fun x => f x t) U :=
    fun x hx => ((ha hx t t.property).comp_of_eq
      (f := fun x : V => (x,(t.val : ℂ))) (analyticAt_id.prod analyticAt_const) rfl).differentiableAt.differentiableWithinAt
  obtain ⟨g,hg,he⟩ := Cauchy.Families.lift (Cauchy.families V) ho f hc hd
  apply ((segment h).analyticAt _ |>.comp (hg p hp)).congr
  filter_upwards [ho.mem_nhds hp] with x hx
  change (∫ t in a..b, g x (projIcc a b h t)) = _
  apply intervalIntegral.integral_congr
  intro t ht'
  rw [uIcc_of_le h] at ht'
  simp only [projIcc_of_mem h ht',he x hx,f]

theorem sub_real_ne {z : ℂ} (hz : z.im ≠ 0) (t : ℝ) : (t : ℂ) - z ≠ 0 :=
  sub_ne_zero.mpr (fun e => hz (by rw [← e,ofReal_im]))

theorem kernel_integral {z : ℂ} (hz : z.im ≠ 0) :
    (∫ t : ℝ in a..b, ((t : ℂ) - z)⁻¹) = log (b-z) - log (a-z) := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun t : ℝ => log ((t : ℂ) - z))
  · intro t _
    have hh : (t : ℂ) - z ∈ slitPlane := mem_slitPlane_iff.mpr (Or.inr (by simp [hz]))
    simpa using ((Complex.hasDerivAt_log hh).comp (t : ℂ) (h := fun w : ℂ => w - z)
      ((hasDerivAt_id' (t : ℂ)).sub_const z)).comp_ofReal
  · exact (continuous_ofReal.sub continuous_const |>.continuousOn.inv₀
      (fun t _ => sub_real_ne hz t)).intervalIntegrable

end Oka.Cartan
