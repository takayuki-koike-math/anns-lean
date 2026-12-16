module

public import Oka.ScalarModel
public import Mathlib.Analysis.Normed.Group.FunctionSeries

/-! Normal convergence of the tail corrections in the vanishing ideal. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Cartan
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1650000
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
variable {D : Opens V} {R : Axes V} {K A B : Set V} {U W : Opens D} {F : AbSheaf D}


variable {Z : Set V}

namespace ScalarModel
variable (M : ScalarModel F Z) (E : Exhaustion R D)

def small (n : ℕ) (s : ASec F (E.L n)) : Prop :=
  ∀ x ∈ region (E.L n), ‖M.val s x‖ ≤ (1/2 : ℝ)^n

theorem sum : E.Sum (M.small E) := by
  intro d hd
  let f (n i : ℕ) := M.val (d (n+i))
  let g (n : ℕ) (x : V) := ∑' i : ℕ, f n i x
  have hm (n i : ℕ) := region_mono (E.mono (Nat.le_add_right n i))
  have hb (n i : ℕ) : ∀ x ∈ region (E.L n), ‖f n i x‖ ≤ (1/2 : ℝ)^i :=
    fun x hx => (hd _ x (hm n i hx)).trans (pow_le_pow_of_le_one (by norm_num)
      (by norm_num) (Nat.le_add_left i n))
  have hs := summable_geometric_of_lt_one (r := (1/2:ℝ)) (by norm_num) (by norm_num)
  have hh (n : ℕ) : AnalyticOnNhd ℂ (g n) (region (E.L n)) := by
    have ha (i : ℕ) : DifferentiableOn ℂ (f n i) (region (E.L n)) :=
      fun x hx => ((M.hol _ _ (hm n i hx)).differentiableAt).differentiableWithinAt
    let := FiniteDimensional.proper ℂ V
    apply Cauchy.analyticOnNhd_of_differentiableOn (region_open _)
    exact (Preparation.holomorphic_locally_uniform_limit_fderiv (region_open (E.L n))
      (fun k => DifferentiableOn.fun_sum (fun i _ => ha i))
      (tendstoUniformlyOn_tsum_nat (f := f n) hs (hb n)).tendstoLocallyUniformlyOn).1
  have hz (n : ℕ) : ∀ x ∈ region (E.L n), x ∈ Z → g n x = 0 := by
    intro x hx h
    refine (tsum_congr (g := fun _ => (0:ℂ)) (fun i => M.zero _ x (hm n i hx) h)).trans ?_
    simp
  choose c hc using fun n => M.realize (g n) (hh n) (hz n)
  refine ⟨c,fun n => sub_eq_iff_eq_add.mp (M.ext _ _ ?_)⟩
  intro x hx
  rw [M.sub _ _ x hx,hc n hx,M.res _ _ hx,hc _ (region_mono (E.inc n) hx)]
  apply sub_eq_iff_eq_add.mpr
  have ht : Summable (fun i => f n i x) :=
    .of_norm_bounded hs (fun i => hb n i x hx)
  rw [show g n x = _ from ht.tsum_eq_zero_add]
  congr 1
  apply tsum_congr
  intro i
  dsimp only [f]
  rw [show n + (i+1) = (n+1)+i by omega]

end ScalarModel

end Oka.Cartan
