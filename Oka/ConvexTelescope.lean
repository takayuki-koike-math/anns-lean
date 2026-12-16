module

public import Oka.ConvexTransfer

/-! Summing differences as analytic representatives, with a bound for the full tail. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Convexity
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan
variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
variable {A : Functions X} {B : Functions Y} {C : Functions Z}
variable {U V W : Opens X} {K L : Set X} {x : X} {I : Type} [Fintype I]

namespace Window
variable {P : Window A}

theorem series {d : ℕ → X → ℂ} {w : ℕ → ℝ} {r : ℝ}
    (hw : HasSum w r) (hd : ∀ n, P.Lift (d n) (w n)) :
    P.Lift (fun x => ∑' n, d n x) r := by
  choose f hf hb he using hd
  let := FiniteDimensional.proper ℂ P.E
  have hlim := tendstoUniformlyOn_tsum_nat (f := f) hw.summable hb
  have hol : AnalyticOnNhd ℂ (fun z => ∑' n, f n z) P.G := by
    apply Cauchy.analyticOnNhd_of_differentiableOn P.G.isOpen
    exact (Preparation.holomorphic_locally_uniform_limit_fderiv P.G.isOpen
      (fun n => DifferentiableOn.fun_sum (fun i _ => (hf i).differentiableOn))
      hlim.tendstoLocallyUniformlyOn).1
  refine ⟨_,hol,fun z hz => ?_,fun x hx => tsum_congr (fun n => he n x hx)⟩
  have h := Summable.of_nonneg_of_le (fun n => norm_nonneg (f n z)) (fun n => hb n _ hz)
    hw.summable
  exact (norm_tsum_le_tsum_norm h).trans ((h.tsum_le_tsum
    (fun n => hb n _ hz) hw.summable).trans_eq hw.tsum_eq)

def limit (t : ℕ → X → ℂ) (x : X) := limUnder atTop (fun n => t n x)

theorem telescope {t : ℕ → X → ℂ} {r : ℝ} {k : ℕ}
    (h : ∀ n, P.Lift (fun x => t (n+k+1) x - t (n+k) x) (r * (1/2:ℝ)^n)) :
    P.Lift (fun x => limit t x - t k x) (r * 2) := by
  have hg : HasSum (fun n : ℕ => r * (1/2:ℝ)^n) (r * 2) := by
    convert (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num)).mul_left r using 1
    norm_num
  apply (series hg h).congr
  intro x hx
  let d := fun n : ℕ => t (n+k+1) x - t (n+k) x
  have hs : Summable d := Summable.of_norm_bounded hg.summable (fun n => (h n).bound hx)
  have ht : Tendsto (fun n => t n x) atTop (𝓝 ((∑' n, d n) + t k x)) := by
    apply (tendsto_add_atTop_iff_nat k).mp
    refine (hs.hasSum.tendsto_sum_nat.add_const (t k x)).congr' (Eventually.of_forall fun n => ?_)
    change (∑ i ∈ Finset.range n, d i) + t k x = t (n+k) x
    have e := Finset.sum_range_sub (fun i => t (i+k) x) n
    simp only [show ∀ i : ℕ, i+1+k = i+k+1 from fun i => by omega, zero_add] at e
    exact (congrArg (· + t k x) e).trans (sub_add_cancel _ _)
  change (∑' n, d n) = limit t x - t k x
  rw [limit,ht.limUnder_eq,add_sub_cancel_right]

end Window
end Oka.Grauert.Convexity
