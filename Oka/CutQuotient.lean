module

public import Oka.CutEvaluation
public import Oka.CutRecursion

/-! The pointwise quotient is a regular function. Glue the normally convergent tail with the finite recurrence where s is invertible. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Cut
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Stein AnalyticSheaf Transfer Montel Summation
variable {X : Type} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
  [SecondCountableTopology X] {A : Functions X} {U L : Opens X}
variable (sm : Smooth A)
variable {s : Coeff A.R U} {k : L ≤ U} {x : Grid → Coeff A.R U}



omit [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X] in
theorem hol_glue {f : U → ℂ} (h : ∀ p : U, ∃ (W : Opens X) (j : W ≤ U), p.val ∈ W ∧
    ∃ a : Coeff A.R W, ∀ y : W, A.ev y a = f (Opens.inclusion j y)) :
    ∃ b : Coeff A.R U, ∀ y : U, A.ev y b = f y := by
  let F (x : X) := if hx : x ∈ U then f ⟨x,hx⟩ else 0
  have e (p : U) : F p = f p := by simp [F,p.property]
  obtain ⟨a,ha⟩ := A.glue (U := U) (f := F) (by
    intro x hx
    obtain ⟨W,j,hp,b,hb⟩ := h ⟨x,hx⟩
    exact ⟨W,j,hp,b,fun y => (hb y).trans (e _).symm⟩)
  exact ⟨a,fun y => (ha y).trans (e _)⟩

omit [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X] in
include sm in
theorem hol_inverse (s : Coeff A.R U) (h : ∀ p : U, A.ev p s ≠ 0) :
    ∃ a : Coeff A.R U, ∀ p : U, A.ev p a = (A.ev p s)⁻¹ := by
  let c := (sm U).some
  have he : regular A U (fun p => (A.ev p s)⁻¹) := by
    apply c.backward
    intro p
    have ha := Cauchy.analyticOnNhd_of_differentiableOn Metric.isOpen_ball (c.forward s p)
      _ (Metric.mem_ball_self (c.pos p))
    exact ha.inv (h _)
  obtain ⟨a,ha⟩ := he
  exact ⟨a,fun p => congrFun ha p⟩

omit [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X] in
include sm in
theorem hol_outer (a : ℕ → Coeff A.R U) (h : ∀ p : U, A.ev p s ≠ 0) (n : ℕ) :
    ∃ b : Coeff A.R U, ∀ p : U, A.ev p b = out (A.ev p s) (fun j => A.ev p (a j)) n := by
  obtain ⟨t,ht⟩ := hol_inverse sm s h
  induction n with
  | zero => exact ⟨a 0 * t,fun p => by rw [map_mul,ht,out,div_eq_mul_inv]⟩
  | succ n ih =>
    obtain ⟨b,hb⟩ := ih
    exact ⟨(a (n+1) + b) * t,fun p => by rw [map_mul,map_add,hb,ht,out,div_eq_mul_inv]⟩

theorem tail_condition (h : OpenCut A s k) (hx : Rates A x)
    (he : Eval (hol sm L) (coeffAxis s k) x 0) (i : ℕ) (p : U) :
    TailCondition (A.ev p s) (fun n => A.ev p (x (i,n))) := by
  intro hp
  let y : L := ⟨p.val,(h p).mpr hp⟩
  have e := (hol_eval sm h hx).mp he i y
  rw [Pi.zero_apply,map_zero] at e
  refine ⟨e,fun d => ?_⟩
  obtain ⟨_,ha⟩ := hol_series sm h hx i d
  exact (hol_series_ev sm ha y).summable

theorem hol_quotient (h : OpenCut A s k) (hx : Rates A x)
    (he : Eval (hol sm L) (coeffAxis s k) x 0) (i n : ℕ) :
    ∃ b : Coeff A.R U, ∀ p : U, A.ev p b =
      quotient (A.ev p s) (fun j => A.ev p (x (i,j))) n := by
  apply hol_glue
  intro p
  by_cases hp : p.val ∈ L
  · obtain ⟨a,ha⟩ := hol_series sm h hx i (n+1)
    refine ⟨L,k,hp,-a,fun y => ?_⟩
    rw [map_neg,quotient,ite_eq_left ((h _).mp y.property)]
    exact congrArg Neg.neg (hol_series_ev sm ha y).tsum_eq.symm
  · let S := {y : U | A.ev y s ≠ 0}
    have ho : IsOpen S := isOpen_ne_fun (A.cont s) continuous_const
    let W : Opens X := ⟨Subtype.val '' S,U.isOpen.isOpenMap_subtypeVal _ ho⟩
    have j : W ≤ U := by rintro _ ⟨x,_,rfl⟩; exact x.property
    have e : A.ev p s ≠ 0 := fun hz => hp ((h p).mpr (by simp [hz]))
    have hn (y : W) : A.ev y (ρ A.R j s) ≠ 0 := by
      obtain ⟨u,hu,hy⟩ := y.property
      rw [A.res,← show u = (⟨y.val,j y.property⟩ : U) from Subtype.ext hy]
      exact hu
    obtain ⟨b,hb⟩ := hol_outer sm (fun m => ρ A.R j (x (i,m))) hn n
    refine ⟨W,j,⟨p,e,rfl⟩,b,fun y => ?_⟩
    rw [hb]
    have hy := hn y
    simp only [A.res] at hy ⊢
    let z := A.ev (Opens.inclusion j y) s
    let a := fun m => A.ev (Opens.inclusion j y) (x (i,m))
    have r := quotient_recurs (tail_condition sm h hx he i (Opens.inclusion j y))
    change out z a n = quotient z a n
    clear hb
    induction n with
    | zero => rw [out,div_eq_iff hy,mul_comm]; exact r.1.symm
    | succ n ih => rw [out,ih,div_eq_iff hy,mul_comm]; exact (r.2 n).symm

end Oka.Grauert.Cut
