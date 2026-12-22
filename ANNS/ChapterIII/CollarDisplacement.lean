module

public import ANNS.ChapterIII.CollarPush

/-! # ANNS III.2.158. A nonnegative height variation, strictly positive near a chosen point -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1390000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Bumping.Collar

open Set Filter Metric ComplexTangent Plurisubharmonic
open scoped Topology ContDiff
open Oka.Stein Oka.Grauert
open ANNS.ChapterIII.Bumping.Support
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {A : Functions X} {K : Set X} {U W : Opens X} {v : X → ℝ}
    {p : X} {a b : Coordinate A}
variable {P Q : X × ℝ → X}
variable (B : Region A) (u : H B.a.dim)

theorem push_speed (l : Smooth A v) (i : p ∈ B.a.e.source) :
    speed v (push B u) p =
      B.cutoff p * fderiv ℝ (v ∘ B.a.e.symm) (B.a.e p) u := by
  let f (t : ℝ) := B.a.e p + (t * B.cutoff p) • u
  have h : HasDerivAt f (B.cutoff p • u) 0 := by
    simpa only [one_mul] using
      ((((hasDerivAt_id' (0 : ℝ)).mul_const (B.cutoff p)).smul_const u).const_add (B.a.e p))
  have r : f 0 = B.a.e p := by simp [f]
  have d : DifferentiableAt ℝ (v ∘ B.a.e.symm) (f 0) := by
    rw [r]
    exact (Germ.scalar l (a := B.a) i).diff
  have b := d.hasFDerivAt.comp_hasDerivAt _ h
  rw [r,map_smul,smul_eq_mul] at b
  apply HasDerivAt.deriv
  apply b.congr_of_eventuallyEq
  exact Eventually.of_forall fun t => congrArg v (ite_eq_left i)

theorem direction (g : Regular A v p) :
    ∃ (a : Coordinate A) (u : H a.dim), p ∈ a.e.source ∧
      0 < fderiv ℝ (v ∘ a.e.symm) (a.e p) u := by
  obtain ⟨b,m,l⟩ := g
  let D := fderiv ℝ (v ∘ b.e.symm) (b.e p)
  have h : ∃ w, D w ≠ 0 := by
    by_contra! t
    exact l (ContinuousLinearMap.ext fun x => t x)
  obtain ⟨w,r⟩ := h
  rcases r.lt_or_gt with r|r
  · exact ⟨b,-w,m,show 0 < D (-w) by rw [map_neg]; exact neg_pos.mpr r⟩
  exact ⟨b,w,m,r⟩

theorem local_push [T2Space X] (d : Coordinates A) (l : Smooth A v) (g : Regular A v p) :
    ∃ (P : X × ℝ → X) (D : Set X), Motion A P ∧ IsOpen D ∧ p ∈ D ∧
      (∀ x, 0 ≤ speed v P x) ∧ ∀ x ∈ D, 0 < speed v P x := by
  obtain ⟨a,z,m,h⟩ := direction g
  have c : ContinuousAt (fun y => fderiv ℝ (v ∘ a.e.symm) y z) (a.e p) :=
    ((l.at_source m).continuousAt_fderiv (by simp)).clm_apply continuousAt_const
  obtain ⟨r,q,k⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    ((a.e.open_target.eventually_mem (a.e.map_source m)).and (c.eventually (lt_mem_nhds h)))
  let R : Region A := ⟨a,a.e p,r,q,fun _ hy => (k hy).1⟩
  have pos (x) (t : 0 < R.cutoff x) : 0 < speed v (push R z) x := by
    have y := R.localized x t.ne'
    rw [push_speed R z l y.1]
    exact mul_pos t (k (ball_subset_closedBall y.2)).2
  refine ⟨push R z,{x | 0 < R.cutoff x},motion_push R z d,
    isOpen_lt continuous_const (R.continuous d),?_,?_,pos⟩
  · have b : R.cutoff (a.e.symm (a.e p)) = 1 := R.center
    rw [a.e.left_inv m] at b
    exact zero_lt_one.trans_eq b.symm
  intro x
  rcases (R.nonneg x).eq_or_lt with b|b
  · simp only [speed,push_zero R z b.symm,deriv_const',le_refl]
  exact (pos x b).le

end ANNS.ChapterIII.Bumping.Collar
