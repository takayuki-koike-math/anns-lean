module

public import ANNS.ChapterIII.FiniteLiftCounts
public import Mathlib.Analysis.Complex.OpenMapping
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Topology.Algebra.Polynomial

/-! # Finite proper open maps given by independent complex powers -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000

open Set Function Topology ANNS.SimplicialStars
open scoped Classical
namespace ANNS.ChapterIII.Triangulations

namespace DiagonalPower
open Polynomial

variable {I : Type} {n : I → ℕ}

def power (n : I → ℕ) (x : I → ℂ) (i : I) := x i ^ n i

theorem proper (hn : ∀ i, 0 < n i) : IsProperMap (power n) := by
  apply IsProperMap.pi_map (f := fun i (z : ℂ) => z ^ n i)
  intro i
  have hp := Polynomial.isProperMap_eval (Polynomial.X ^ n i : Polynomial ℂ)
    (by rw [degree_X_pow]; exact_mod_cast hn i)
  simpa only [eval_pow,eval_X] using hp

theorem isOpen (hn : ∀ i, 0 < n i) : IsOpenMap (power n) := by
  refine IsOpenMap.piMap (f := fun i (z : ℂ) => z ^ n i) ?_
    (Filter.Eventually.of_forall fun i z => IsAlgClosed.exists_pow_nat_eq z (hn i))
  intro i
  have h : AnalyticOnNhd ℂ (fun z : ℂ => z ^ n i) univ := fun _ _ => analyticAt_id.pow _
  rcases h.is_constant_or_isOpenMap with ⟨c,hc⟩|e
  · have d := (hc 0).trans (hc 1).symm
    rw [zero_pow (hn i).ne',one_pow] at d
    exact (zero_ne_one d).elim
  exact e

theorem finite [Finite I] (hn : ∀ i, 0 < n i) (y : I → ℂ) :
    (power n ⁻¹' {y}).Finite := by
  let f (x : ↥(power n ⁻¹' {y})) (i : I) : ↥(nthRootsFinset (n i) (y i)) :=
    ⟨x.val i,(mem_nthRootsFinset (hn i) _).mpr (congrFun (show power n x.val = y from x.property) i)⟩
  apply Set.finite_coe_iff.mp
  apply Finite.of_injective f
  exact fun _ _ he => Subtype.ext (funext fun i => congrArg Subtype.val (congrFun he i))

theorem scale (hn : ∀ i, 0 < n i) {y z : I → ℂ} (he : ∀ i, y i = 0 ↔ z i = 0) :
    ∃ u : I → ℂ, (∀ i, u i ≠ 0) ∧ ∀ i, u i ^ n i * y i = z i := by
  suffices ∀ i, ∃ a : ℂ, a ≠ 0 ∧ a ^ n i * y i = z i by
    choose u hu hv using this
    exact ⟨u,hu,hv⟩
  intro i
  by_cases hy : y i = 0
  · exact ⟨1,one_ne_zero,by rw [hy,(he i).mp hy,mul_zero]⟩
  obtain ⟨a,ha⟩ := IsAlgClosed.exists_pow_nat_eq (z i / y i) (hn i)
  refine ⟨a,?_,by rw [ha,div_mul_cancel₀ _ hy]⟩
  rintro rfl
  rw [zero_pow (hn i).ne'] at ha
  exact div_ne_zero (mt (he i).mpr hy) hy ha.symm

theorem count (hn : ∀ i, 0 < n i) {y z : I → ℂ} (he : ∀ i, y i = 0 ↔ z i = 0) :
    (power n ⁻¹' {y}).ncard = (power n ⁻¹' {z}).ncard := by
  obtain ⟨u,hu,hv⟩ := scale hn he
  let f := fun x : I → ℂ => fun i => u i * x i
  have hb : BijOn f (power n ⁻¹' {y}) (power n ⁻¹' {z}) := by
    refine ⟨?_,?_,?_⟩
    · intro x hx
      change power n x = y at hx
      change power n (f x) = z
      funext i
      change (u i * x i) ^ n i = z i
      rw [mul_pow,show x i ^ n i = y i from congrFun hx i,hv]
    · intro x _ x' _ h
      exact funext fun i => mul_left_cancel₀ (hu i) (congrFun h i)
    intro x hx
    change power n x = z at hx
    refine ⟨fun i => x i / u i,?_,funext fun i => mul_div_cancel₀ _ (hu i)⟩
    change power n _ = y
    funext i
    change (x i / u i) ^ n i = y i
    rw [div_pow,show x i ^ n i = z i from congrFun hx i,← hv]
    exact mul_div_cancel_left₀ _ (pow_ne_zero _ (hu i))
  exact hb.ncard_eq

end DiagonalPower
end ANNS.ChapterIII.Triangulations
