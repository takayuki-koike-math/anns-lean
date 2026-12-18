module

public import Oka.AnalyticEvaluationAgree
public import Oka.AnalyticEvaluationTaylor
public import Oka.ProductAtlas

/-! Transport agreement on two factors to the analytic product, including linear forms mixing both sets of variables. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticEvaluation
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing Normalize Cartan AnalyticGerm ProductGerm Cartesian
variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
variable {A : Functions X} {B : Functions Y} {H : Functions Z}
variable {x : X} {y : Y} {z : Z}
variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
variable [NormedAddCommGroup W] [NormedSpace ℂ W]
variable {u : X → V} {v : Y → W} {s : Z → V} {t : Z → W}
variable (a : Atlas A) (b : Atlas B)
variable {C : Type} [CommRing C] {K : Ideal C}
variable {α : baseStalk A x →+* C} {β : baseStalk B y →+* C} {γ : baseStalk H z →+* C}

variable {θ : P a b x y →+* C}

theorem left_agree (l : ∀ r, θ (fst a b x y r) = α r)
    (hu : VectorHol A x u) (k : Agree α γ u s) :
    Agree θ γ (fun w => u w.1) s := by
  intro i r d hr hd
  obtain ⟨t,ht⟩ := of_hol (hu i)
  rw [hr.unique (rep_fst a b y ht),l]
  exact k i _ _ ht hd

theorem right_agree (r : ∀ d, θ (snd a b x y d) = β d)
    (hv : VectorHol B y v) (k : Agree β γ v t) :
    Agree θ γ (fun w => v w.2) t := by
  intro i p d hp hd
  obtain ⟨q,hq⟩ := of_hol (hv i)
  rw [hp.unique (rep_snd a b x hq),r]
  exact k i _ _ hq hd

theorem pair_agree (l : ∀ r, θ (fst a b x y r) = α r) (r : ∀ d, θ (snd a b x y d) = β d)
    (hu : VectorHol A x u) (hv : VectorHol B y v)
    (hs : VectorHol H z s) (ht : VectorHol H z t) (k : Agree α γ u s) (j : Agree β γ v t) :
    Agree θ γ (fun w => (u w.1,v w.2)) (fun w => (s w,t w)) :=
  Agree.pair (pull_vector (fstMap a b) (x := (x,y)) hu) hs
    (pull_vector (sndMap a b) (x := (x,y)) hv) ht (left_agree a b l hu k) (right_agree a b r hv j)

theorem pair_scalar (d : Atlas H) (l : ∀ r, θ (fst a b x y r) = α r)
    (e : ∀ w, α (scalar a x w) = γ (scalar d z w)) (w : ℂ) :
    θ (scalar (Cartesian.atlas a b) (x,y) w) = γ (scalar d z w) := by
  have m := (rep_fst a b y (x := x) (rep_const a w)).unique (rep_const (Cartesian.atlas a b) w)
  rw [← m,l,e]
end Oka.Grauert.AnalyticEvaluation
