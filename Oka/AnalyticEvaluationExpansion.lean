module

public import Oka.AnalyticEvaluationVector
public import Oka.Hadamard

/-! A Hadamard expansion evaluated on a reduced analytic germ. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticEvaluation
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing Normalize Cartan AnalyticGerm
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y} {x : X} {y : Y}
variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
variable [NormedAddCommGroup W] [NormedSpace ℂ W]
variable {I J : Type}
variable {u : X → V} {v : Y → V} {F : V → ℂ}

theorem expansion [Fintype I] (a : Atlas A) (e : V ≃L[ℂ] (I → ℂ)) {p : V}
    {c : I → V → ℂ} (he : ∀ z, F z - F p = ∑ i, c i z * coord e p i z)
    {r : baseStalk A x} {t d : I → baseStalk A x}
    (hr : Rep A r (F ∘ u))
    (ht : ∀ i, Rep A (t i) (fun z => e (u z) i))
    (hd : ∀ i, Rep A (d i) (c i ∘ u)) :
    r - scalar a x (F p) = ∑ i, d i * (t i - scalar a x (e p i)) := by
  have hr' := hr.sub (rep_const a (F p))
  have hs := rep_sum Finset.univ (a := fun i => d i * (t i - scalar a x (e p i)))
    (u := fun i z => c i (u z) * (e (u z) i - e p i))
    (fun i _ => (hd i).mul ((ht i).sub (rep_const a (e p i))))
  apply hr'.unique
  apply hs.congr
  refine Eventually.of_forall fun z => ?_
  simpa only [coord,map_sub,Pi.sub_apply,Function.comp_apply] using (he (u z)).symm

theorem coordinates [Fintype I] (e : V ≃L[ℂ] (I → ℂ)) (h : VectorHol A x u) :
    ∃ t : I → baseStalk A x, ∀ i, Rep A (t i) (fun z => e (u z) i) := by
  choose t ht using fun i : I => of_hol
    (h ((ContinuousLinearMap.proj i).comp e.toContinuousLinearMap))
  exact ⟨t,ht⟩

variable {C : Type} [CommRing C]

def Agree (α : baseStalk A x →+* C) (β : baseStalk B y →+* C)
    (u : X → V) (v : Y → V) : Prop :=
  ∀ l : V →L[ℂ] ℂ, ∀ r s, Rep A r (l ∘ u) → Rep B s (l ∘ v) → α r = β s
end Oka.Grauert.AnalyticEvaluation
