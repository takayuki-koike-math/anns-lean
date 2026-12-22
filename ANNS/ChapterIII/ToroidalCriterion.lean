module

public import ANNS.ChapterIII.ToroidalContinuation
public import ANNS.ChapterIII.ToroidalTT

/-! # ANNS III.2.202. The arithmetic criterion and constancy of invariant functions -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 250000
set_option maxRecDepth 5800
set_option backward.defeqAttrib.useBackward true

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open Set Filter Function Metric ANNS Topology
open scoped Topology Classical Real
namespace ANNS.ChapterIII.Kazama.Toroidal

open Suspension
open Pluriharmonic.Punctured (τ τ_ne_zero branch branch_analytic branch_exp)

variable {a : ℂ} {θ : ℝ} {x y : E} {f g : E → ℂ}

variable {u : ℂ} (A : Windows a) (hu : ‖u‖ = 1)

open ANNS.AnnularCauchy Oka.Cauchy
variable {s t : ℝ}


include A hu in
theorem solvable_iff (k : Nonresonant u) : Solvable a u ↔ Bound u :=
  ⟨bound_of_solvable A hu k,solvable A hu⟩

include A in
theorem summand_criterion (h : Irrational θ) :
    AllConstant a θ ↔ Bound (phase θ) :=
  (all_iff A θ).trans (solvable_iff A (phase_norm θ) (regular h))

include A in
theorem tt_criterion (h : Irrational θ) :
    AllConstant a θ ↔ TT 0 θ := (summand_criterion A h).trans tt_233.symm

include A hu in
theorem unique_invariant (k : Nonresonant u) (h : AnalyticOnNhd ℂ f Ω)
    (e : ∀ x ∈ Ω,f (twist a u x) = f x) :
    ∃ c : ℂ,∀ x ∈ Ω,f x = c := by
  have eq : matched A (circular_star hu) (cut A h) := by
    have hv (x : E) (hx : x ∈ Ω) : f (twist a u x) - f x = raw 0 x.2 := by
      rw [e _ hx,sub_self,raw,extend_eq _ (show x.2 ∈ starPlane from hx.2),map_zero]
      rfl
    exact (cut_formula A hu h _ hv).trans (map_zero _)
  let b := bandMean A.mpos A.second (cut A h).2
  have hv : b ∈ LinearMap.ker (operator (circular_star hu)).toLinearMap :=
    match_fixed A _ _ eq
  rw [ker_eq _ hu k] at hv
  obtain ⟨c,hc⟩ := hv
  have diag : diagonal A (constants c) = cut A h := by
    change constants c = b at hc
    rw [hc]; exact diagonal_match A circular_star hu _ eq
  refine ⟨c,fun x hx => ?_⟩
  obtain ⟨n,i,j⟩ := choose_iter A A.hpos hx.1
  have it (m : ℤ) : f (iterate a u m x) = f x := by
    induction m using by_step with
    | p => rw [iter_zero]
    | e q => rw [add_comm q,← iter_comp A hu,iter_one,e _ (iter_star A hu q hx)]
  rw [← it n]
  let y := iterate a u n x
  have p : A.h ≤ ‖y.1‖ := i
  have l : ‖y.1‖ < A.top := j
  have hw : y.2 ≠ 0 := (iter_star A hu n hx).2
  change f y = c
  by_cases q : ‖y.1‖ < A.M
  · let z : Suspension.patch starPlane A.l A.M := ⟨y,⟨A.seam.trans_le p,q⟩,hw⟩
    have he := congrArg (fun t : E0 A starPlane => readBand t.1 z) diag
    change readBand (embed _ _ (constants c)) z = f y at he
    rw [read_embed,constant_value] at he
    exact he.symm
  let z : Suspension.patch starPlane A.m A.top := ⟨y,⟨A.middle.trans_le (not_lt.mp q),l⟩,hw⟩
  have he := congrArg (fun t : E0 A starPlane => readBand t.2 z) diag
  change readBand (embed _ _ (constants c)) z = f y at he
  rw [read_embed,constant_value] at he
  exact he.symm

end ANNS.ChapterIII.Kazama.Toroidal
