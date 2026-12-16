module

public import Oka.CechColumns

/-! Leray comparison in all degrees by successive lifts. The forward map
requires just the covering condition. Only the reverse map needs acyclicity. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Cech
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf
variable {X : Type} [TopologicalSpace X] {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {M N : SheafOfModules.{0} R} {I : Type} {Ω Λ Δ : I → Opens X}
variable {U V W : Opens X} {l : List I} {a : I} {n : ℕ}
open Resolution
variable {J : InjectiveResolution M} {r q : ℕ}



/-- A staircase in the double complex, from a Čech cocycle of a syzygy
to a section of a later syzygy. No splitting of any map is chosen. -/
inductive Link (J : InjectiveResolution M) (Ω : I → Opens X) (U : Opens X) (l : List I) :
    ∀ {n q : ℕ}, Co (syz J n) Ω U l (q+1) → ∀ {r : ℕ}, Sec (syz J r) U → Prop
  | base {n : ℕ} (t : Sec (syz J n) U) : Link J Ω U l (δ (aug Ω l t)) t
  | next {n q r : ℕ} {x : Co (syz J n) Ω U l (q+2)} {t : Sec (syz J r) U}
      (y : Co (term J n) Ω U l (q+1)) (e : δ y = act (inc J n) x)
      (prev : Link J Ω U l (act (proj J n) y) t) : Link J Ω U l x t

variable {x x' : Co (syz J n) Ω U l (q+1)} {z z' : Sec (syz J r) U}

namespace Link

theorem forward (hc : U ≤ l.toFinset.sup Ω) (hr : n+q = r)
    (hx : δ x = 0) : ∃ z : Sec (syz J r) U, Link J Ω U l x z := by
  induction q generalizing n with
  | zero =>
    rw [Nat.add_zero] at hr
    subst r
    obtain ⟨t,rfl⟩ := cycle_lift x hx hc
    exact ⟨t,.base t⟩
  | succ q ih =>
    obtain ⟨y,hy⟩ := row_exact (act (inc J n) x) (by rw [δ_act,hx,act_zero])
    obtain ⟨z,hz⟩ := ih (n := n+1) (x := act (proj J n) y) (by omega)
      (by rw [δ_act,hy,proj_inc_zero])
    exact ⟨z,.next y hy hz⟩

theorem backward (ha : Leray M Ω U l) (hr : n+q = r) (z : Sec (syz J r) U) :
    ∃ x : Co (syz J n) Ω U l (q+1), δ x = 0 ∧ Link J Ω U l x z := by
  induction q generalizing n with
  | zero =>
    rw [Nat.add_zero] at hr
    subst r
    exact ⟨_,δδ _,.base z⟩
  | succ q ih =>
    obtain ⟨w,hw,hz⟩ := ih (n := n+1) (by omega)
    obtain ⟨y,hy⟩ := lift_bottom ha w (by trivial)
    obtain ⟨x,hx⟩ := exact_column (J := J) (n := n) (δ y) (by rw [← δ_act,hy,hw])
    refine ⟨x,inc_inj J n ?_,.next y hx.symm ?_⟩
    · rw [← δ_act,hx,δδ,act_zero]
    · rw [hy]; exact hz

theorem sub (h : Link J Ω U l x z) (k : Link J Ω U l x' z') :
    Link J Ω U l (x-x') (z-z') := by
  induction h with
  | base t =>
    cases k with
    | base =>
      rw [← δ_sub,show aug Ω l t - aug Ω l z' = aug Ω l (t-z') from at_zero _ _ rfl]
      exact .base _
  | next y e _ ih =>
    cases k with
    | next y' e' prev' =>
      refine .next (y-y') ?_ ?_
      · rw [δ_sub,e,e',act_sub]
      · rw [act_sub]; exact ih prev'

theorem smul (h : Link J Ω U l x z) (a : Coeff R U) :
    Link J Ω U l (mul a x) (a • z) := by
  induction h with
  | base t =>
    rw [← δ_mul,show mul a (aug Ω l t) = aug Ω l (a • t) from at_zero _ _ (by
      change ρ R le_rfl a • t = a • t; rw [ρ_id])]
    exact .base _
  | next y e _ ih =>
    refine .next (mul a y) ?_ ?_
    · rw [δ_mul,e,act_mul]
    · rw [act_mul]; exact ih

theorem restrict (h : Link J Ω U l x z) (k : Λ ≤ Ω) (i : V ≤ U) :
    Link J Λ V l (res k i x) (rst _ i z) := by
  induction h with
  | base t =>
    rw [← δ_res,show res k i (aug Ω l t) = aug Λ l (rst _ i t) from at_zero _ _ rfl]
    exact .base _
  | next y e _ ih =>
    refine .next (res k i y) ?_ ?_
    · rw [δ_res,e,act_res]
    · rw [act_res]; exact ih

theorem boundary (h : Link J Ω U l x z) (hc : U ≤ l.toFinset.sup Ω)
    (hx : Coboundary J n x) : Boundary J r z := by
  induction h with
  | @base n t =>
    obtain ⟨w,hw,hb⟩ := hx
    have e : w .nil = t := sub_eq_zero.mp (aug_inj hc _ (by
      rw [show aug Ω l ((show Sec (syz J n) U from w .nil) - t) = w - aug Ω l t from at_zero _ _ rfl,δ_sub,hw,sub_self]))
    rw [← e]
    exact hb
  | @next n q r x t y e _ ih =>
    obtain ⟨w,hw,_⟩ := hx
    obtain ⟨u,hu⟩ := row_exact (y - act (inc J n) w) (by rw [δ_sub,δ_act,hw,e,sub_self])
    apply ih
    refine ⟨act (proj J n) u,?_,bottom_proj _⟩
    rw [δ_act,hu,act_sub,proj_inc_zero,sub_zero]

theorem coboundary (h : Link J Ω U l x z) (ha : Leray M Ω U l)
    (hz : Boundary J r z) : Coboundary J n x := by
  induction h with
  | base t => exact ⟨aug Ω l t,rfl,hz⟩
  | @next n q r x t y e _ ih =>
    obtain ⟨w,hw,hb⟩ := ih hz
    obtain ⟨u,hu⟩ := lift_bottom ha w hb
    obtain ⟨v,hv⟩ := exact_column (J := J) (n := n) (y - δ u)
      (by rw [act_sub,← δ_act,hu,hw,sub_self])
    refine ⟨v,inc_inj J n ?_,by trivial⟩
    rw [← δ_act,hv,δ_sub,δδ,sub_zero,e]
end Link

end Oka.Grauert.Cech
