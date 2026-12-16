module

public import Oka.FrameBounds
public import Mathlib.Analysis.Normed.Group.FunctionSeries

/-! Normally convergent tails of coefficients solve the gluing equation for coherent modules. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Cartan.Sec
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
open AnalyticSheaf Transfer
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
variable {D : Opens V} {R : Axes V} {K A B : Set V} {U W T Y : Opens D}
variable {I J L : Type}
variable {M : Mod D}


theorem sum_coeff {a : ℕ → RingOn U} {w : ℕ → ℝ} (hw : Summable w)
    (ha : ∀ k (x : U), ‖eval x (a k)‖ ≤ w k) :
    ∃ b : RingOn U, ∀ x : U, HasSum (fun k => eval x (a k)) (eval x b) := by
  let f (k : ℕ) := fn (a k)
  have hh (k) : ∀ y ∈ region U, ‖f k y‖ ≤ w k := by
    rintro _ ⟨x,hx,rfl⟩
    rw [show f k x = _ from functionOfSection_value D U (a k) ⟨x,hx⟩]
    exact ha k ⟨x,hx⟩
  let := FiniteDimensional.proper ℂ V
  have hlim := tendstoUniformlyOn_tsum_nat (f := f) hw hh
  have hol : AnalyticOnNhd ℂ (fun x => ∑' k, f k x) (region U) := by
    apply Cauchy.analyticOnNhd_of_differentiableOn (region_open _)
    exact (Preparation.holomorphic_locally_uniform_limit_fderiv (region_open U)
      (fun n => DifferentiableOn.fun_sum (fun i _ => (analytic_fn (a i)).differentiableOn))
      hlim.tendstoLocallyUniformlyOn).1
  refine ⟨ofHol _ hol,fun x => ?_⟩
  have he : (fun k => eval x (a k)) = fun k => f k x.val := by
    funext k
    exact (functionOfSection_value D U (a k) x).symm
  rw [he]
  exact (Summable.of_norm_bounded hw (fun n => hh n _ (mem_region.mpr x.property))).hasSum

variable {E : Exhaustion R D}
namespace Frames

variable {F : Frames E M} {H ε : ℕ → ℝ} {m : ∀ n, F.matrix n} {b : ∀ n, F.CoeffAt n}

theorem sum_rows (hm : ∀ n, F.bounded n (m n) (H n))
    (he : ∀ n, 0 < ε n) (h : F.Rate H ε)
    (hb : ∀ n i (x : E.L n), ‖eval x (b n i)‖ ≤ ε n) :
    ∃ c : ∀ n, F.CoeffAt n, ∀ n, c n = b n + F.down n (m n) (c (n+1)) := by
  have hs := summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  choose c hc using fun n (i : F.J n) => sum_coeff (a := fun k => F.terms m b k n i)
    (hs.mul_left (ε n)) (fun k => term_bound hm he h hb k n i)
  refine ⟨c,?_⟩
  intro n
  funext i
  apply ext
  intro x
  let y : E.L (n+1) := ⟨x.val,E.inc n x.property⟩
  rw [Pi.add_apply,map_add,eval_down,← (hc n i x).tsum_eq,
    (hc n i x).summable.tsum_eq_zero_add]
  simp only [terms,eval_down]
  congr 1
  have ha (j : F.J (n+1)) := (hc (n+1) j y).mul_right (eval x (m n j i))
  exact (Summable.tsum_finsetSum (s := Finset.univ) (fun j _ => (ha j).summable)).trans
    (Finset.sum_congr rfl (fun j _ => (ha j).tsum_eq))

theorem sum (hl : ∀ n, F.Links n (m n)) (hm : ∀ n, F.bounded n (m n) (H n))
    (he : ∀ n, 0 < ε n) (h : F.Rate H ε) : E.Sum (F.Small ε) := by
  intro d hd
  choose b hb hb' using hd
  obtain ⟨c,hc⟩ := sum_rows hm he h hb'
  refine ⟨fun n => combine (F.gen n) (c n) (),?_⟩
  intro n
  have e := congrArg (combine (F.gen n)) (hc n)
  rw [map_add,hb,F.combine_down _ (hl n)] at e
  exact congrFun e ()

end Frames

/-- Theorem B for an open exhausted by compact coordinate bricks. -/
theorem vanish (E : Exhaustion R D) (hM : Coherent (OX D) M) (n : ℕ) :
    Subsingleton ((ab M).H (n+1)) := by
  obtain ⟨F⟩ := frames E hM
  choose m H hl hh hm using F.link hM
  obtain ⟨ε,he,hr⟩ := F.weights hh
  exact acyclic E (coherent_split R hM) (F.approx hM he) (Frames.sum hl hm he hr) n

end Oka.Cartan.Sec
