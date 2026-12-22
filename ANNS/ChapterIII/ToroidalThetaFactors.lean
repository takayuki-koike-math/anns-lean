module

public import ANNS.ChapterIII.ToroidalSkew

/-! # ANNS III.2.202. Every factor is reducible to a theta factor exactly in case (233) -/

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

variable {Γ : Type} [AddCommGroup Γ] {p : Γ →+ E}

theorem Factor.theta_log (F : Factor p) {i : Γ} {L : Lin} {c : ℂ}
    (e : ∀ x,Complex.exp (f x) = F.value i x) (h : Holomorphic g)
    (j : ∀ x, g (x + p i) - g x = (f x - L x) - c) :
    ThetaTerm ((F.adjust g h).value i) := by
  refine ⟨L,c,fun x => ?_⟩
  change F.value i x * Complex.exp (g x - g (x+p i)) = _
  rw [← e,← Complex.exp_add]
  congr 1
  linear_combination -(j x)

theorem theta_of_bound (A : Windows a) (d : Bound (phase θ)) : AllTheta a θ := by
  intro F
  obtain ⟨f,hf,ef⟩ := (F.hol e₁).logarithm
  obtain ⟨g,hg,eg⟩ := (F.hol e₂).logarithm
  obtain ⟨b,hb,eb⟩ := (F.hol e₃).logarithm
  have h₁ := F.constant_skew hf hg ef eg
  have h₂ := F.constant_skew hf hb ef eb
  have h₃ := F.constant_skew hg hb eg eb
  have i : periods a θ e₁ = p₁ := vert _
  have j : periods a θ e₂ = p₂ := vert _
  have k : periods a θ e₃ = generator a θ := hori_one
  rw [i,j] at h₁
  rw [i,k] at h₂
  rw [j,k] at h₃
  obtain ⟨L,M,N,s,t,r⟩ := closed_triple h₁ h₂ h₃
  obtain ⟨H,c,hH,h1,h2,h3⟩ := solve_three A d (hf.sub (fun x => L.analyticAt x))
    (hg.sub (fun x => M.analyticAt x)) (hb.sub (fun x => N.analyticAt x)) s t r
  apply F.linearizable_iff.mpr
  refine ⟨H,hH,(F.adjust H hH).theta_of_basis ?_ ?_ ?_⟩
  · exact F.theta_log (L:=L) (c:=0) ef hH fun x => by rw [i,sub_zero]; exact h1 x
  · exact F.theta_log (L:=M) (c:=0) eg hH fun x => by rw [j,sub_zero]; exact h2 x
  exact F.theta_log (L:=N) (c:=c) eb hH fun x => by rw [k]; exact h3 x

theorem theta_iff (A : Windows a) (h : Irrational θ) :
    AllTheta a θ ↔ Bound (phase θ) :=
  ⟨fun e => (summand_criterion A h).mp e.constant,theta_of_bound A⟩

theorem theta_iff_TT (A : Windows a) (h : Irrational θ) :
    AllTheta a θ ↔ TT 0 θ := (theta_iff A h).trans tt_233.symm

end ANNS.ChapterIII.Kazama.Toroidal
