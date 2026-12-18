module

public import Oka.AnalyticEvaluationExpansion
public import Oka.ProductGermFibre

/-! Analytic substitution in a local algebra is determined to arbitrary order by the constants and linear coordinate germs. -/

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

variable {C : Type} [CommRing C] {K : Ideal C}

theorem taylor [FiniteDimensional ℂ V] (a : Atlas A) (b : Atlas B)
    {α : baseStalk A x →+* C} {β : baseStalk B y →+* C}
    (hc : ∀ z, α (scalar a x z) = β (scalar b y z))
    (hK : ∀ s ∈ ProductGerm.maximalAt B y, β s ∈ K)
    (hu : VectorHol A x u) (hv : VectorHol B y v)
    (h : u x = v y) (k : Agree α β u v)
    (n : ℕ) {r : baseStalk A x} {s : baseStalk B y}
    (hf : AnalyticAt ℂ F (u x)) (hr : Rep A r (F ∘ u)) (hs : Rep B s (F ∘ v)) :
    α r - β s ∈ K ^ n := by
  induction n generalizing F r s with
  | zero => simp
  | succ n ih =>
    let L := Fin (Module.finrank ℂ V)
    let e : V ≃L[ℂ] (L → ℂ) := (Module.finBasis ℂ V).equivFun.toContinuousLinearEquiv
    obtain ⟨c,hd,he⟩ := hadamard e hf
    obtain ⟨t,ht⟩ := coordinates e hu
    obtain ⟨w,hw⟩ := coordinates e hv
    choose d hd' using fun i => of_hol (compose a hu (hd i))
    choose g hg using fun i => of_hol (compose b hv (by rw [← h]; exact hd i :
      AnalyticAt ℂ (c i) (v y)))
    have ea := congrArg α (expansion a e he hr ht hd')
    have eb := congrArg β (expansion b e he hs hw hg)
    rw [map_sub,hc,map_sum] at ea
    rw [map_sub,map_sum] at eb
    rw [pow_succ,← sub_sub_sub_cancel_right (α r) (β s) (β (scalar b y (F (u x)))),
      ea,eb,← Finset.sum_sub_distrib]
    refine Ideal.sum_mem _ fun i _ => ?_
    have l := k ((ContinuousLinearMap.proj i).comp e.toContinuousLinearMap)
      _ _ (ht i) (hw i)
    rw [map_mul,map_mul,map_sub,map_sub,hc,l,← sub_mul]
    apply Ideal.mul_mem_mul (ih (hd i) (hd' i) (hg i))
    rw [← map_sub]
    apply hK
    rw [mem_maximal,map_sub,sub_eq_zero]
    exact (hw i).eval.trans ((congrArg (fun a => e a i) h.symm).trans
      (rep_const (x := y) b _).eval.symm)

theorem artin [FiniteDimensional ℂ V] (a : Atlas A) (b : Atlas B)
    {α : baseStalk A x →+* C} {β : baseStalk B y →+* C}
    (hc : ∀ z, α (scalar a x z) = β (scalar b y z))
    (hK : ∀ s ∈ ProductGerm.maximalAt B y, β s ∈ K)
    (hu : VectorHol A x u) (hv : VectorHol B y v)
    (h : u x = v y) (k : Agree α β u v)
    {n : ℕ} (hn : K ^ n = ⊥) {r : baseStalk A x} {s : baseStalk B y}
    (hf : AnalyticAt ℂ F (u x)) (hr : Rep A r (F ∘ u)) (hs : Rep B s (F ∘ v)) :
    α r = β s := by
  have m := taylor a b hc hK hu hv h k n hf hr hs
  rw [hn,Ideal.mem_bot,sub_eq_zero] at m
  exact m
end Oka.Grauert.AnalyticEvaluation
