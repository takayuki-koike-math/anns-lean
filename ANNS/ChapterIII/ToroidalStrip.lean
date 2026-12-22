module

public import ANNS.ChapterIII.ToroidalBandSolution

/-! # ANNS III.2.202. An open fundamental annulus and its translates -/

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


abbrev strip := Suspension.patch starPlane A.l A.top

theorem strip_sub : strip A ⊆ Ω := fun _ h => ⟨from_annulus A.pos h.1,h.2⟩

theorem strip_open : IsOpen (strip A) := patch_open _ _ _

theorem solve_strip (hu : ‖u‖ = 1) (d : Bound u) (h : AnalyticOnNhd ℂ f Ω) :
    ∃ (G : E → ℂ) (c : ℂ), AnalyticOnNhd ℂ G (strip A) ∧
      ∀ x ∈ strip A, twist a u x ∈ strip A → G (twist a u x) - G x = f x - c := by
  obtain ⟨B,D,c,hB,hD,e,l⟩ := solve_annuli A hu d h
  let G (x : E) := if ‖x.1‖ < A.M then B x else D x
  have left (x : E) (hx : x ∈ Suspension.patch starPlane A.l A.M) : G x = B x :=
    ite_eq_left hx.1.2
  have right (x : E) (hx : x ∈ Suspension.patch starPlane A.m A.top) : G x = D x := by
    unfold G
    split_ifs with j
    · exact (e x ⟨hx.1.1,j⟩ hx.2).symm
    rfl
  refine ⟨G,c,fun x hx => ?_,fun x hx ht => ?_⟩
  · by_cases t : ‖x.1‖ < A.M
    · have p : x ∈ Suspension.patch starPlane A.l A.M := ⟨⟨hx.1.1,t⟩,hx.2⟩
      exact (hB x p).congr (((patch_open _ _ _).eventually_mem p).mono fun y hy => (left y hy).symm)
    have q : x ∈ Suspension.patch starPlane A.m A.top :=
      ⟨⟨A.middle.trans_le (not_lt.mp t),hx.1.2⟩,hx.2⟩
    exact (hD x q).congr (((patch_open _ _ _).eventually_mem q).mono fun y hy => (right y hy).symm)
  have j : ‖a*x.1‖ < ‖a‖*A.h := ht.1.2
  rw [norm_mul] at j
  have r : ‖x.1‖ < A.h := lt_of_mul_lt_mul_left j A.amp.le
  rw [left x ⟨⟨hx.1.1,r.trans A.below⟩,hx.2⟩,right _ ⟨A.shift_seam ⟨hx.1.1,r⟩,ht.2⟩]
  exact l x ⟨hx.1.1,r⟩ hx.2

include hu in
theorem reaches (hx : x ∈ Ω) : ∃ n,iterate a u n x ∈ strip A := by
  obtain ⟨n,i,j⟩ := choose_iter A A.hpos hx.1
  exact ⟨n,⟨A.seam.trans_le i,j⟩,(iter_star A hu n hx).2⟩

include hu in
theorem one_step {m : ℤ} (p : 0 < m) (hx : x ∈ strip A)
    (hy : iterate a u m x ∈ strip A) : m = 1 := by
  by_contra h
  have k := advance A (show 0 < m-1 by omega) x u
  have j := advance A (show (0:ℤ) < 1 by omega) (iterate a u (m-1) x) u
  rw [iter_comp A hu,show 1+(m-1)=m by omega] at j
  have e : A.h < ‖(iterate a u (m-1) x).1‖ :=
    A.below.trans (A.width.trans_le
      ((mul_le_mul_of_nonneg_left hx.1.1.le A.amp.le).trans k))
  exact (not_lt_of_ge (le_trans (mul_le_mul_of_nonneg_left e.le A.amp.le) j)) hy.1.2

end ANNS.ChapterIII.Kazama.Toroidal
