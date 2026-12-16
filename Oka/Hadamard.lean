module

public import Oka.Jump
public import Oka.FibreDivision

/-! Local division by coordinate differences via a telescoping sum of analytic divided differences. -/

@[expose] public section
noncomputable section
open Set Filter
open scoped Topology ContDiff Classical
namespace Oka.Cartan
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
open Metric Complex
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]


variable {p x : V} {f : V → ℂ} {I : Type} [Fintype I]

def coord (e : V ≃L[ℂ] (I → ℂ)) (p : V) (i : I) (x : V) := e (x - p) i

omit [Fintype I] [FiniteDimensional ℂ V] in
theorem coord_hol (e : V ≃L[ℂ] (I → ℂ)) (p : V) (i : I) (x : V) :
    AnalyticAt ℂ (coord e p i) x :=
  (((ContinuousLinearMap.proj i).comp e.toContinuousLinearMap).analyticAt _).comp
    (analyticAt_id.sub analyticAt_const)

theorem hadamard (e : V ≃L[ℂ] (I → ℂ)) (hf : AnalyticAt ℂ f p) :
    ∃ c : I → V → ℂ, (∀ i, AnalyticAt ℂ (c i) p) ∧
      ∀ x, f x - f p = ∑ i, c i x * coord e p i x := by
  let v := fun i : I => e.symm (Pi.single i 1)
  let w := fun (s : Finset I) (x : V) => p + ∑ i ∈ s, coord e p i x • v i
  have hz (s : Finset I) : w s p = p := by simp [w,coord]
  have hw (s : Finset I) : AnalyticAt ℂ (w s) p := by
    unfold w
    apply AnalyticAt.add analyticAt_const
    exact Finset.analyticAt_fun_sum _ (fun i _ =>
      (coord_hol e p i p).smul (analyticAt_const (v := v i)))
  have aux (s : Finset I) : ∃ c : I → V → ℂ, (∀ i, AnalyticAt ℂ (c i) p) ∧
      ∀ x, f (w s x) - f p = ∑ i, c i x * coord e p i x := by
    induction s using Finset.induction_on with
    | empty => exact ⟨fun _ _ => 0,fun _ => analyticAt_const,by simp [w]⟩
    | @insert i s hi ih =>
      obtain ⟨c,hc,he⟩ := ih
      let d := fun x => slopeAt (v i) f (w s x) (coord e p i x)
      have hd : AnalyticAt ℂ d p := by
        have h := slope_hol (e := v i) hf 0 (by simpa)
        exact h.comp_of_eq (f := fun x => (w s x,coord e p i x))
          ((hw s).prod (coord_hol e p i p)) (by simp [hz,coord])
      refine ⟨fun j x => c j x + if i = j then d x else 0,fun j => (hc j).add ?_,fun x => ?_⟩
      · by_cases h : i = j
        · simp only [h,ite_true] at *; assumption
        · simp only [h,ite_false]; exact analyticAt_const
      · have hi' : w (insert i s) x = w s x + coord e p i x • v i := by
          simp only [w,Finset.sum_insert hi]; abel
        have hp : f (w (insert i s) x) - f (w s x) = d x * coord e p i x := by
          rw [hi']
          by_cases h : coord e p i x = 0
          · simp [h]
          · unfold d
            rw [slope_value _ h,div_mul_cancel₀ _ h]
        simp only [add_mul,Finset.sum_add_distrib,ite_mul,zero_mul,Finset.sum_ite_eq,
          Finset.mem_univ,ite_true,← he]
        rw [← hp]
        abel
  have hall (x : V) : w Finset.univ x = x := by
    apply e.injective
    funext i
    simp only [w,v,map_add,Pi.add_apply,map_sum,map_smul,e.apply_symm_apply,Finset.sum_apply,Pi.smul_apply,
      Pi.single_apply,smul_eq_mul,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq,Finset.mem_univ,
      ite_true,coord,map_sub,Pi.sub_apply]
    abel
  simpa only [hall] using aux Finset.univ

end Oka.Cartan
