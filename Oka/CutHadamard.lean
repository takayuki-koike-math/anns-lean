module

public import Oka.CutJets
public import Oka.Hadamard
public import Oka.Noetherian

/-! Global division by affine coordinates and continuous dependence of finite jets in the sense of null sequences. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace
open scoped Topology Classical
namespace Oka.Grauert.Cut
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Cartan
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
variable {p : V} {f : V → ℂ} {I : Type} [Fintype I]

theorem entire_hadamard (e : V ≃L[ℂ] (I → ℂ)) (hf : ∀ x, AnalyticAt ℂ f x) :
    ∃ c : I → V → ℂ, (∀ i x, AnalyticAt ℂ (c i) x) ∧
      ∀ x, f x - f p = ∑ i, c i x * coord e p i x := by
  let v := fun i : I => e.symm (Pi.single i 1)
  let w := fun (s : Finset I) (x : V) => p + ∑ i ∈ s, coord e p i x • v i
  have hw (s : Finset I) (y : V) : AnalyticAt ℂ (w s) y := by
    unfold w
    apply AnalyticAt.add analyticAt_const
    exact Finset.analyticAt_fun_sum _ (fun i _ =>
      (coord_hol e p i y).smul (analyticAt_const (v := v i)))
  have aux (s : Finset I) : ∃ c : I → V → ℂ, (∀ i x, AnalyticAt ℂ (c i) x) ∧
      ∀ x, f (w s x) - f p = ∑ i, c i x * coord e p i x := by
    induction s using Finset.induction_on with
    | empty => exact ⟨fun _ _ => 0,fun _ _ => analyticAt_const,by simp [w]⟩
    | @insert i s hi ih =>
      obtain ⟨c,hc,he⟩ := ih
      let d := fun x => slopeAt (v i) f (w s x) (coord e p i x)
      have hd (y : V) : AnalyticAt ℂ d y := by
        have h := slope_hol (e := v i) (hf (w s y)) (coord e p i y) (hf _)
        exact h.comp_of_eq (f := fun x => (w s x,coord e p i x))
          ((hw s y).prod (coord_hol e p i y)) rfl
      refine ⟨fun j x => c j x + if i = j then d x else 0,fun j y => (hc j y).add ?_,fun x => ?_⟩
      · by_cases h : i = j
        · simp only [h,ite_true]; exact hd _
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


def constGerm (V : Type) [NormedAddCommGroup V] [NormedSpace ℂ V] : ℂ →+* HolGerm V where
  toFun z := HolGerm.ofFun (fun _ => z) analyticAt_const
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

def maximal (V : Type) [NormedAddCommGroup V] [NormedSpace ℂ V] : Ideal (HolGerm V) :=
  RingHom.ker HolGerm.value

omit [FiniteDimensional ℂ V] in
theorem germ_local : IsLocalRing (HolGerm V) := by
  apply IsLocalRing.of_isUnit_or_isUnit_one_sub_self
  intro u
  by_cases e : HolGerm.value u = 0
  · exact Or.inr (HolGerm.isUnit_of_value_ne_zero _ (by simp [e]))
  exact Or.inl (HolGerm.isUnit_of_value_ne_zero _ e)

omit [FiniteDimensional ℂ V] in
theorem maximal_ne_top : maximal V ≠ ⊤ :=
  fun e => one_ne_zero (α := ℂ) ((map_one (HolGerm.value (V := V))).symm.trans
    (show (1 : HolGerm V) ∈ maximal V from e.symm ▸ Submodule.mem_top))

end Oka.Grauert.Cut
