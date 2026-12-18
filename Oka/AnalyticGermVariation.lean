module

public import Oka.Hadamard

/-! Analytic divided differences for several displacements with a common moving origin. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace
open scoped Topology ContDiff Classical
namespace Oka.Grauert.AnalyticGerm
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Cartan
variable {U V W : Type} [NormedAddCommGroup U] [NormedSpace ℂ U]
variable [NormedAddCommGroup V] [NormedSpace ℂ V]
variable [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
variable {p : U} {f : W → ℂ} {b : U → W}
variable {I : Type} [Fintype I]

/-- Telescoping along finitely many directions. Both the base point and all
increments may vary holomorphically. No division at a zero is needed. -/
theorem variation (v : I → W) (δ : I → U → ℂ) (hb : AnalyticAt ℂ b p)
    (hf : AnalyticAt ℂ f (b p)) (hdlt : ∀ i, AnalyticAt ℂ (δ i) p)
    (hzero : ∀ i, δ i p = 0) :
    ∃ c : I → U → ℂ, (∀ i, AnalyticAt ℂ (c i) p) ∧
      ∀ x, f (b x + ∑ i, δ i x • v i) - f (b x) = ∑ i, c i x * δ i x := by
  let w := fun (s : Finset I) (x : U) => b x + ∑ i ∈ s, δ i x • v i
  have hz (s : Finset I) : w s p = b p := by simp [w,hzero]
  have hw (s : Finset I) : AnalyticAt ℂ (w s) p := by
    unfold w
    apply AnalyticAt.add hb
    exact Finset.analyticAt_fun_sum _ (fun i _ =>
      (hdlt i).smul (analyticAt_const (v := v i)))
  have aux (s : Finset I) : ∃ c : I → U → ℂ, (∀ i, AnalyticAt ℂ (c i) p) ∧
      ∀ x, f (w s x) - f (b x) = ∑ i, c i x * δ i x := by
    induction s using Finset.induction_on with
    | empty => exact ⟨fun _ _ => 0,fun _ => analyticAt_const,by simp [w]⟩
    | @insert i s hi ih =>
      obtain ⟨c,hc,he⟩ := ih
      let d := fun x => slopeAt (v i) f (w s x) (δ i x)
      have hd : AnalyticAt ℂ d p := by
        have h := slope_hol (e := v i) hf 0 (by simpa)
        exact h.comp_of_eq (f := fun x => (w s x,δ i x))
          ((hw s).prod (hdlt i)) (by simp [hz,hzero])
      refine ⟨fun j x => c j x + if i = j then d x else 0,fun j => (hc j).add ?_,fun x => ?_⟩
      · by_cases h : i = j
        · simp only [h,ite_true] at *; assumption
        · simp only [h,ite_false]; exact analyticAt_const
      · have hi' : w (insert i s) x = w s x + δ i x • v i := by
          simp only [w,Finset.sum_insert hi]; abel
        have hp : f (w (insert i s) x) - f (w s x) = d x * δ i x := by
          rw [hi']
          by_cases h : δ i x = 0
          · simp [h]
          · unfold d
            rw [slope_value _ h,div_mul_cancel₀ _ h]
        simp only [add_mul,Finset.sum_add_distrib,ite_mul,zero_mul,Finset.sum_ite_eq,
          Finset.mem_univ,ite_true,← he]
        rw [← hp]
        abel
  exact aux Finset.univ
end Oka.Grauert.AnalyticGerm
